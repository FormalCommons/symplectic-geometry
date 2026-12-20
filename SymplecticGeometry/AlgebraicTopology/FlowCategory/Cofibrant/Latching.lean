/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Basic
public import SymplecticGeometry.CategoryTheory.Limits.Latching

/-!
# The latching map of a flow module at a stratum

For a flow module `W`, a predicate `empty` on the objects of its category and a stratum `s` of `W`
at a triple `t` (`s : W.strata empty t`), the latching map of `W` at `s` is the map to
`W.totalObj s` from the colimit of the objects `W.totalObj s'` over the strata `s'` of `W` at `t`
with `s' < s`, along the maps `FlowModule.stratumMap` [Pardon2016, §7.4]. It is the latching map,
in the sense of Reedy diagrams [Hovey1999, §5.1], at the top element `s` of the restriction of
`FlowModule.totalObjFunctor W t` to the strata of `W` below `s`.

Each stratum of `W` below a boundary stratum is a boundary stratum
(`FlowModule.mem_boundaryStrata_of_le`), so at a boundary stratum `s` the latching map of `W` is
also that of the boundary diagram `FlowModule.boundaryDiagram W empty t` at `s`, by
`CategoryTheory.Functor.latchingMapArrowIso`.

## Main definitions and results

* `FlowModule.iicDiagram W empty s`: the functor `s' ↦ W.totalObj s'` on the strata of `W` at `t`
  below `s`, a poset whose top element is `s`.
* `FlowModule.stratumLatchingMap W empty s`: the latching map of `FlowModule.iicDiagram W empty s`
  at its top element, a map to `W.totalObj s`. As it is reducible, `Functor.ι_latchingMap` says
  that it restricts to `FlowModule.stratumMap` on every stratum of `W` strictly below `s`.
* `FlowModule.stratumLatchingMapArrowIso W empty hs`: for a stratum `s` of `W` that is a boundary
  stratum, the latching map of `W` at `s` is isomorphic as an arrow to the latching map of
  `FlowModule.boundaryDiagram W empty t` at `s`, by the identity of `W.totalObj s` on targets
  (`FlowModule.stratumLatchingMapArrowIso_hom_right`), and on latching objects by the colimit
  injections (`FlowModule.ι_stratumLatchingMapArrowIso_hom_left` and its inverse).

## Implementation notes

The latching objects are taken under `HasColimit` hypotheses on their diagrams, as the boundary
colimit is in `FlowCategory/Cofibrant/Basic.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [M. Hovey, *Model categories*][Hovey1999], §5.1, for latching objects.
-/

public section

open CategoryTheory Limits

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) {t : Triple P}

/-- The objects of a flow module `W` along the strata of `W` at `t` below a stratum `s` of `W`:
the restriction of `FlowModule.totalObjFunctor W t` to `Set.Iic s`, a poset whose top element is
`s`. -/
-- An `abbrev` with explicit fields, as `FlowModule.boundaryDiagram` is, so that its objects are
-- `W.totalObj s'.val.val` at reducible transparency.
noncomputable abbrev iicDiagram (s : W.strata empty t) : Set.Iic s ⥤ C where
  obj s' := W.totalObj s'.val.val
  map f := W.stratumMap (leOfHom f)

/-- The latching map of a flow module `W` at a stratum `s` of `W` [Pardon2016, §7.4]: the map to
`W.totalObj s` from the colimit of the objects `W.totalObj s'` over the strata `s'` of `W` with
`s' < s`, that is, the latching map of `FlowModule.iicDiagram W empty s` at its top element. -/
noncomputable abbrev stratumLatchingMap (s : W.strata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    (W.iicDiagram empty s).latchingObj ⊤ ⟶ W.totalObj s.val :=
  (W.iicDiagram empty s).latchingMap ⊤

variable {W empty} in
/-- For a boundary stratum `s` of `W`, the strata of `W` below `s` as boundary strata. -/
def iicToBoundaryStrata {s : W.strata empty t} (hs : s.val ∈ W.boundaryStrata empty t) :
    Set.Iic s ↪o W.boundaryStrata empty t :=
  OrderEmbedding.ofMapLEIff
    (fun s' ↦ ⟨s'.val.val, mem_boundaryStrata_of_le s'.val.property s'.property hs⟩)
    fun _ _ ↦ Iff.rfl

variable {W empty} in
@[simp]
lemma coe_iicToBoundaryStrata_apply {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t) (s' : Set.Iic s) :
    (iicToBoundaryStrata hs s' : Stratum t) = s'.val.val :=
  (rfl)

variable {W empty} in
/-- Every boundary stratum below `s` is the image of a stratum of `W` below `s`. -/
lemma exists_iicToBoundaryStrata_eq {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t) (r : W.boundaryStrata empty t)
    (hr : r < ⟨s.val, hs⟩) : ∃ s', iicToBoundaryStrata hs s' = r :=
  ⟨⟨⟨r.val, (mem_boundaryStrata_iff.1 r.property).1⟩, hr.le⟩, rfl⟩

/-- For a stratum `s` of `W` that is a boundary stratum, the latching map of `W` at `s` is
isomorphic as an arrow to the latching map of the boundary diagram `W.boundaryDiagram empty t` at
`s`, by the identity of `W.totalObj s` on targets: the strata of `W` strictly below `s` are the
boundary strata strictly below `s`. -/
noncomputable def stratumLatchingMapArrowIso {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    Arrow.mk (W.stratumLatchingMap empty s) ≅
      Arrow.mk ((W.boundaryDiagram empty t).latchingMap ⟨s.val, hs⟩) :=
  Functor.latchingMapArrowIso (F := W.boundaryDiagram empty t) (G := W.iicDiagram empty s)
    (b := ⊤) (b' := ⟨s.val, hs⟩)
    (iicToBoundaryStrata hs) rfl (exists_iicToBoundaryStrata_eq hs) (Iso.refl _)

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_hom_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    (W.stratumLatchingMapArrowIso empty hs).hom.right = 𝟙 _ :=
  (Functor.latchingMapArrowIso_hom_right _ _ _ _).trans
    ((Category.id_comp _).trans (eqToHom_refl _ _))

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_inv_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    (W.stratumLatchingMapArrowIso empty hs).inv.right = 𝟙 _ :=
  (Functor.latchingMapArrowIso_inv_right _ _ _ _).trans
    ((Category.comp_id _).trans (eqToHom_refl _ _))

variable {W empty} in
/-- On the colimit injection at a stratum `j` of `W` strictly below `s`, the map of latching
objects of `FlowModule.stratumLatchingMapArrowIso` is the colimit injection at `j` as a boundary
stratum. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIso_hom_left {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)]
    (j : Set.Iio (⊤ : Set.Iic s)) :
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j ≫
        (W.stratumLatchingMapArrowIso empty hs).hom.left =
      colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
        ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
          j.property⟩ :=
  (Functor.ι_latchingMapArrowIso_hom_left _ _ _ _ j).trans (Category.id_comp _)

variable {W empty} in
/-- On the colimit injection at a boundary stratum `j` strictly below `s`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIso` is the colimit injection at `j` as a
stratum of `W` below `s`. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIso_inv_left {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)]
    (j : Set.Iio (⊤ : Set.Iic s)) :
    colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
          ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
            j.property⟩ ≫
        (W.stratumLatchingMapArrowIso empty hs).inv.left =
      colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j := by
  rw [← cancel_mono (W.stratumLatchingMapArrowIso empty hs).hom.left]
  simp

end FlowModule

end SymplecticGeometry

end
