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

At the top stratum of a triple `u` in the support of `W`, the latching map of `W` is the boundary
inclusion of `W` at `u`: the strata of `W` strictly below the top stratum are the boundary strata.

At a stratum `s` with a single factor `u`, the latching map of `W` is the boundary inclusion of
`W` at `u`: the embedding `Stratum.singleFactorEmbedding`, a composite of face maps, carries the
strata of `u` onto the strata of `t` below `s`, keeping their factors and the maps of `W`
between them (`FlowModule.stratumMap_singleFactorEmbedding`), and the top stratum of `u` onto
`s`. So `CategoryTheory.Functor.latchingMapArrowIso` identifies the latching map of `W` at `s`
with that at the top stratum of `u`, which is the boundary inclusion at `u` by the case above.
The product case, in `FlowCategory/Cofibrant/LatchingProd.lean`, is built the same way.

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
* `FlowModule.boundaryStrataOrderIsoIioTop hu`: for a triple `u` in the support of `W`, the order
  isomorphism from the boundary strata of `W` at `u` to the strata of `W` strictly below the top
  stratum of `u`.
* `FlowModule.boundaryInclusionArrowIsoStratumLatchingMap W empty hu`: the boundary inclusion of
  `W` at such a triple `u` is isomorphic as an arrow to the latching map of `W` at the top stratum
  of `u`, by the inverse of `FlowModule.totalObjTopIso` on targets
  (`FlowModule.boundaryInclusionArrowIsoStratumLatchingMap_hom_right`), and on colimits by the
  colimit injections (`FlowModule.ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left` and its
  inverse).
* `FlowModule.iicSingleFactorEmbedding e`: for a stratum `s` of `W` with the single factor `u`
  (`e : s.val.factors = [u]`), the embedding `Stratum.singleFactorEmbedding` from the strata of
  `W` at `u` to those below `s`, and `FlowModule.iicDiagramSingleFactorIso W empty e`, which
  identifies the diagram of `W` below the top stratum of `u` with the restriction of the diagram
  below `s` along it.
* `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion W empty e`: the latching map of `W` at
  such a stratum `s` is isomorphic as an arrow to `FlowModule.boundaryInclusion W empty u`, by
  `FlowModule.totalObjIsoOfFactorsEqSingleton` (`W.totalObj s ≅ W.obj u`) on targets, and on
  latching objects by the colimit injections
  (`FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left` and its inverse).

## Implementation notes

The latching objects are taken under `HasColimit` hypotheses on their diagrams, as the boundary
colimit is in `FlowCategory/Cofibrant/Basic.lean`. At the top stratum of `u`, and at a stratum
with the single factor `u`, the latching object exists when the boundary colimit of `W` at `u`
does (`FlowModule.hasColimit_latchingDiagram_iicDiagram_top`,
`FlowModule.hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton`), so the isomorphisms
with the boundary inclusion take only the hypothesis on the boundary diagram, and their
statements use these instances. Likewise, at a boundary stratum `s`, the latching object of the
boundary diagram at `s` exists when that of `W` at `s` does
(`FlowModule.hasColimit_latchingDiagram_boundaryDiagram`), so
`FlowModule.stratumLatchingMapArrowIso` takes only the hypothesis on the latter.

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

variable {W empty} in
/-- For a stratum `s` of `W` that is a boundary stratum, if the latching object of `W` at `s`
exists, so does that of the boundary diagram `W.boundaryDiagram empty t` at `s`: the strata of `W`
strictly below `s` are the boundary strata strictly below `s`. -/
lemma hasColimit_latchingDiagram_boundaryDiagram {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩) :=
  Functor.hasColimit_latchingDiagram_of_iso (F := W.boundaryDiagram empty t)
    (G := W.iicDiagram empty s) (b := ⊤) (b' := ⟨s.val, hs⟩)
    (iicToBoundaryStrata hs) rfl (exists_iicToBoundaryStrata_eq hs) (Iso.refl _)

/-- For a stratum `s` of `W` that is a boundary stratum, the latching map of `W` at `s` is
isomorphic as an arrow to the latching map of the boundary diagram `W.boundaryDiagram empty t` at
`s`, by the identity of `W.totalObj s` on targets: the strata of `W` strictly below `s` are the
boundary strata strictly below `s`. The latching object of the boundary diagram at `s` is taken to
exist by `FlowModule.hasColimit_latchingDiagram_boundaryDiagram`. -/
noncomputable def stratumLatchingMapArrowIso {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    haveI := hasColimit_latchingDiagram_boundaryDiagram hs
    Arrow.mk (W.stratumLatchingMap empty s) ≅
      Arrow.mk ((W.boundaryDiagram empty t).latchingMap ⟨s.val, hs⟩) :=
  haveI := hasColimit_latchingDiagram_boundaryDiagram hs
  Functor.latchingMapArrowIso (F := W.boundaryDiagram empty t) (G := W.iicDiagram empty s)
    (b := ⊤) (b' := ⟨s.val, hs⟩)
    (iicToBoundaryStrata hs) rfl (exists_iicToBoundaryStrata_eq hs) (Iso.refl _)

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_hom_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    (W.stratumLatchingMapArrowIso empty hs).hom.right = 𝟙 _ :=
  haveI := hasColimit_latchingDiagram_boundaryDiagram hs
  (Functor.latchingMapArrowIso_hom_right _ _ _ _).trans
    ((Category.id_comp _).trans (eqToHom_refl _ _))

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_inv_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    (W.stratumLatchingMapArrowIso empty hs).inv.right = 𝟙 _ :=
  haveI := hasColimit_latchingDiagram_boundaryDiagram hs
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
    (j : Set.Iio (⊤ : Set.Iic s)) :
    haveI := hasColimit_latchingDiagram_boundaryDiagram hs
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j ≫
        (W.stratumLatchingMapArrowIso empty hs).hom.left =
      colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
        ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
          j.property⟩ :=
  haveI := hasColimit_latchingDiagram_boundaryDiagram hs
  (Functor.ι_latchingMapArrowIso_hom_left _ _ _ _ j).trans (Category.id_comp _)

variable {W empty} in
/-- On the colimit injection at a boundary stratum `j` strictly below `s`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIso` is the colimit injection at `j` as a
stratum of `W` below `s`. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIso_inv_left {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    (j : Set.Iio (⊤ : Set.Iic s)) :
    haveI := hasColimit_latchingDiagram_boundaryDiagram hs
    colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
          ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
            j.property⟩ ≫
        (W.stratumLatchingMapArrowIso empty hs).inv.left =
      colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j := by
  have := hasColimit_latchingDiagram_boundaryDiagram hs
  rw [← cancel_mono (W.stratumLatchingMapArrowIso empty hs).hom.left]
  simp

/-! ### The top stratum -/

section Top

variable {W empty} {u : Triple P} (hu : u ∈ W.support empty)

/-- For a triple `u` in the support of `W`, the boundary strata of `W` at `u` are the strata of
`W` at `u` strictly below the top stratum `Stratum.top u`: an order isomorphism to the elements
of `Set.Iic (Stratum.top u)` below its top element. -/
def boundaryStrataOrderIsoIioTop :
    W.boundaryStrata empty u ≃o Set.Iio (⊤ : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2 hu⟩ :
      W.strata empty u)) where
  toFun r := ⟨⟨⟨r.val, (mem_boundaryStrata_iff.1 r.property).1⟩, Stratum.le_top _⟩,
    lt_top_iff_ne_top.2 <| ne_of_apply_ne
      (fun x : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2 hu⟩ : W.strata empty u) ↦
        (x.val.val : Stratum u)) (mem_boundaryStrata_iff.1 r.property).2⟩
  invFun j := ⟨j.val.val.val, mem_boundaryStrata_iff.2 ⟨j.val.val.property,
    fun h ↦ (show j.val < ⊤ from j.property).ne (Subtype.ext (Subtype.ext h))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma coe_boundaryStrataOrderIsoIioTop_apply (r : W.boundaryStrata empty u) :
    ((boundaryStrataOrderIsoIioTop hu r).val.val.val : Stratum u) = r.val :=
  (rfl)

@[simp]
lemma coe_boundaryStrataOrderIsoIioTop_symm_apply
    (j : Set.Iio (⊤ : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2 hu⟩ : W.strata empty u))) :
    ((boundaryStrataOrderIsoIioTop hu).symm j : Stratum u) = j.val.val.val :=
  (rfl)

/-- For a triple `u` in the support of `W`, if the boundary diagram of `W` at `u` has a colimit,
so has the diagram of `W` along the strata strictly below the top stratum of `u`: the two are the
same diagram along `FlowModule.boundaryStrataOrderIsoIioTop`. -/
lemma hasColimit_latchingDiagram_iicDiagram_top [HasColimit (W.boundaryDiagram empty u)] :
    HasColimit ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram
      ⊤) :=
  have : HasColimit ((boundaryStrataOrderIsoIioTop hu).equivalence.functor ⋙
      (W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤) :=
    -- the composite has the objects and maps of `W.boundaryDiagram empty u`, by unfolding
    -- `boundaryStrataOrderIsoIioTop`
    inferInstanceAs (HasColimit (W.boundaryDiagram empty u))
  hasColimit_of_equivalence_comp (boundaryStrataOrderIsoIioTop hu).equivalence

variable (W empty) in
/-- The boundary inclusion of a flow module `W` at a triple `u` in its support is isomorphic as
an arrow to the latching map of `W` at the top stratum of `u` [Pardon2016, §7.4], by the inverse
of `FlowModule.totalObjTopIso` on targets, and on colimits by the colimit injections along
`FlowModule.boundaryStrataOrderIsoIioTop`
(`FlowModule.ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left` and its inverse). -/
noncomputable def boundaryInclusionArrowIsoStratumLatchingMap
    [HasColimit (W.boundaryDiagram empty u)] :
    haveI := hasColimit_latchingDiagram_iicDiagram_top hu
    Arrow.mk (W.boundaryInclusion empty u) ≅
      Arrow.mk (W.stratumLatchingMap empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩) :=
  haveI := hasColimit_latchingDiagram_iicDiagram_top hu
  Arrow.isoMk
    (HasColimit.isoOfEquivalence (F := W.boundaryDiagram empty u)
      (boundaryStrataOrderIsoIioTop hu).equivalence
      (NatIso.ofComponents (fun r ↦ Iso.refl (W.totalObj r.val))
        fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    (W.totalObjTopIso u).symm
    (colimit.hom_ext fun r ↦ by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.symm_hom,
        HasColimit.ι_isoOfEquivalence_hom_assoc, ι_boundaryInclusion_assoc,
        Functor.ι_latchingMap]
      -- `NatIso.ofComponents_inv_app` does not apply, since the objects of the composite functor
      -- agree with those of `W.boundaryDiagram empty u` only by unfolding
      -- `boundaryStrataOrderIsoIioTop`; the component at `r` is the identity.
      exact (Category.id_comp _).trans (by
        rw [totalMap_def, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        -- the two strata are `r` by `coe_boundaryStrataOrderIsoIioTop_apply`
        rfl))

section

variable [HasColimit (W.boundaryDiagram empty u)]

@[simp]
lemma boundaryInclusionArrowIsoStratumLatchingMap_hom_right :
    (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).hom.right =
      (W.totalObjTopIso u).inv :=
  Arrow.isoMk_hom_right _ _ _

@[simp]
lemma boundaryInclusionArrowIsoStratumLatchingMap_inv_right :
    (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).inv.right =
      (W.totalObjTopIso u).hom :=
  Arrow.isoMk_inv_right _ _ _

/-- On the colimit injection at a boundary stratum `r` of `W` at `u`, the map of colimits of
`FlowModule.boundaryInclusionArrowIsoStratumLatchingMap` is the colimit injection at `r` as a
stratum of `W` strictly below the top stratum, after the identification of the objects along `r`
and along its image under `FlowModule.boundaryStrataOrderIsoIioTop`. -/
@[reassoc (attr := simp)]
lemma ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left (r : W.boundaryStrata empty u) :
    haveI := hasColimit_latchingDiagram_iicDiagram_top hu
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).hom.left =
      eqToHom (congrArg W.totalObj (coe_boundaryStrataOrderIsoIioTop_apply hu r).symm) ≫
        colimit.ι
          ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤)
          (boundaryStrataOrderIsoIioTop hu r) :=
  haveI := hasColimit_latchingDiagram_iicDiagram_top hu
  HasColimit.ι_isoOfEquivalence_hom _ _ r

/-- On the colimit injection at a stratum `j` of `W` strictly below the top stratum of `u`, the
inverse map of colimits of `FlowModule.boundaryInclusionArrowIsoStratumLatchingMap` is the
colimit injection at `j` as a boundary stratum, after the identification of the objects along `j`
and along its preimage under `FlowModule.boundaryStrataOrderIsoIioTop`. -/
@[reassoc (attr := simp)]
lemma ι_boundaryInclusionArrowIsoStratumLatchingMap_inv_left
    (j : Set.Iio (⊤ : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2 hu⟩ : W.strata empty u))) :
    haveI := hasColimit_latchingDiagram_iicDiagram_top hu
    colimit.ι ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤)
          j ≫
        (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).inv.left =
      eqToHom (congrArg W.totalObj (coe_boundaryStrataOrderIsoIioTop_symm_apply hu j).symm) ≫
        colimit.ι (W.boundaryDiagram empty u) ((boundaryStrataOrderIsoIioTop hu).symm j) := by
  have := hasColimit_latchingDiagram_iicDiagram_top hu
  rw [← cancel_mono (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).hom.left]
  simp only [Arrow.mk_left, Category.assoc, Arrow.inv_hom_id_left, Category.comp_id,
    ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left, eqToHom_trans_assoc]
  rw [← colimit.w _ (eqToHom ((boundaryStrataOrderIsoIioTop hu).apply_symm_apply j).symm),
    eqToHom_map]

end

end Top

/-! ### A stratum with a single factor -/

section SingleFactor

variable {W empty} {u : Triple P} {s : W.strata empty t} (e : s.val.factors = [u])

/-- For a stratum `s` of `W` at `t` with the single factor `u`, the embedding
`Stratum.singleFactorEmbedding`, from the strata of `W` at `u` to the strata of `W` at `t` below
`s`. It sends the top stratum of `u` to `s` (`FlowModule.iicSingleFactorEmbedding_top`), and every
stratum of `W` below `s` is in its range (`FlowModule.exists_iicSingleFactorEmbedding_eq`). -/
-- Exposed, so that the objects of the restriction of `FlowModule.iicDiagram` along it are the
-- objects `W.totalObj (Stratum.singleFactorEmbedding e r)` in the statement of
-- `iicDiagramSingleFactorIso_hom_app`.
@[expose]
noncomputable def iicSingleFactorEmbedding :
    Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2
      (mem_support_of_factors_eq_singleton s.property e)⟩ : W.strata empty u) ↪o Set.Iic s :=
  OrderEmbedding.ofMapLEIff
    (fun r ↦ ⟨⟨Stratum.singleFactorEmbedding e r.val.val,
        (singleFactorEmbedding_mem_strata_iff e).2 r.val.property⟩,
      Stratum.singleFactorEmbedding_le e _⟩)
    fun _ _ ↦ (Stratum.singleFactorEmbedding e).le_iff_le

@[simp]
lemma coe_iicSingleFactorEmbedding_apply
    (r : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2
      (mem_support_of_factors_eq_singleton s.property e)⟩ : W.strata empty u)) :
    ((iicSingleFactorEmbedding e r).val.val : Stratum t) =
      Stratum.singleFactorEmbedding e r.val.val :=
  (rfl)

lemma iicSingleFactorEmbedding_top : iicSingleFactorEmbedding e ⊤ = ⊤ :=
  Subtype.ext (Subtype.ext (Stratum.singleFactorEmbedding_top e))

/-- Every stratum of `W` below a stratum `s` with the single factor `u` is the image under
`Stratum.singleFactorEmbedding` of a stratum of `W` at `u`. -/
lemma exists_iicSingleFactorEmbedding_eq (r : Set.Iic s) :
    ∃ x, iicSingleFactorEmbedding e x = r := by
  obtain ⟨x, hx⟩ := Stratum.exists_singleFactorEmbedding_eq e r.property
  have hxW : x ∈ W.strata empty u :=
    (singleFactorEmbedding_mem_strata_iff e).1 (hx ▸ r.val.property)
  exact ⟨⟨⟨x, hxW⟩, Stratum.le_top x⟩, Subtype.ext (Subtype.ext hx)⟩

variable (W empty) in
/-- For a stratum `s` of `W` at `t` with the single factor `u`, the diagram of `W` below the top
stratum of `u` is the restriction of the diagram of `W` below `s` along
`FlowModule.iicSingleFactorEmbedding`: at a stratum `r` of `W` at `u`, it is the identification
of the objects along `r` and along its image, natural by
`FlowModule.stratumMap_singleFactorEmbedding`. -/
noncomputable def iicDiagramSingleFactorIso :
    W.iicDiagram empty
        ⟨Stratum.top u,
          top_mem_strata_iff.2 (mem_support_of_factors_eq_singleton s.property e)⟩ ≅
      (iicSingleFactorEmbedding e).monotone.functor ⋙ W.iicDiagram empty s :=
  NatIso.ofComponents
    (fun r ↦ eqToIso (W.totalObj_eq_of_factors_eq
      (Stratum.factors_singleFactorEmbedding e r.val.val)).symm)
    fun {r₁ r₂} f ↦
      -- stated with the objects `W.totalObj`, in which `simp` can combine the `eqToHom`s
      show W.stratumMap (leOfHom f) ≫ eqToHom (W.totalObj_eq_of_factors_eq
          (Stratum.factors_singleFactorEmbedding e r₂.val.val)).symm =
        eqToHom (W.totalObj_eq_of_factors_eq
          (Stratum.factors_singleFactorEmbedding e r₁.val.val)).symm ≫
          W.stratumMap ((Stratum.singleFactorEmbedding e).le_iff_le.2 (leOfHom f)) by
        simp [W.stratumMap_singleFactorEmbedding e (leOfHom f)]

@[simp]
lemma iicDiagramSingleFactorIso_hom_app
    (r : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2
      (mem_support_of_factors_eq_singleton s.property e)⟩ : W.strata empty u)) :
    (W.iicDiagramSingleFactorIso empty e).hom.app r =
      eqToHom (W.totalObj_eq_of_factors_eq
        (Stratum.factors_singleFactorEmbedding e r.val.val)).symm :=
  (rfl)

@[simp]
lemma iicDiagramSingleFactorIso_inv_app
    (r : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2
      (mem_support_of_factors_eq_singleton s.property e)⟩ : W.strata empty u)) :
    (W.iicDiagramSingleFactorIso empty e).inv.app r =
      eqToHom (W.totalObj_eq_of_factors_eq
        (Stratum.factors_singleFactorEmbedding e r.val.val)) :=
  (rfl)

include e in
/-- For a stratum `s` of `W` with the single factor `u`, if the boundary diagram of `W` at `u` has
a colimit, so has the diagram of `W` along the strata strictly below `s`: along
`FlowModule.iicSingleFactorEmbedding`, it is the diagram of `W` along the strata strictly below
the top stratum of `u`, which has one by `FlowModule.hasColimit_latchingDiagram_iicDiagram_top`. -/
lemma hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton
    [HasColimit (W.boundaryDiagram empty u)] :
    HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤) :=
  haveI := hasColimit_latchingDiagram_iicDiagram_top
    (mem_support_of_factors_eq_singleton s.property e)
  Functor.hasColimit_latchingDiagram_of_iso (iicSingleFactorEmbedding e)
    (iicSingleFactorEmbedding_top e) (fun r _ ↦ exists_iicSingleFactorEmbedding_eq e r)
    (W.iicDiagramSingleFactorIso empty e)

variable (W empty) in
/-- The latching map of a flow module `W` at a stratum `s` of `W` at `t` with the single factor
`u` is isomorphic as an arrow to the boundary inclusion of `W` at `u` [Pardon2016, §7.4], by
`FlowModule.totalObjIsoOfFactorsEqSingleton` on targets
(`FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion_hom_right`). It is the latching map of
`W` at the top stratum of `u`, by `CategoryTheory.Functor.latchingMapArrowIso` along
`FlowModule.iicSingleFactorEmbedding`, followed by the inverse of
`FlowModule.boundaryInclusionArrowIsoStratumLatchingMap`. The latching object of `W` at `s` is
taken to exist by `FlowModule.hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton`. -/
noncomputable def stratumLatchingMapArrowIsoBoundaryInclusion
    [HasColimit (W.boundaryDiagram empty u)] :
    haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
    Arrow.mk (W.stratumLatchingMap empty s) ≅ Arrow.mk (W.boundaryInclusion empty u) :=
  haveI := hasColimit_latchingDiagram_iicDiagram_top
    (mem_support_of_factors_eq_singleton s.property e)
  haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
  (Functor.latchingMapArrowIso (iicSingleFactorEmbedding e) (iicSingleFactorEmbedding_top e)
      (fun r _ ↦ exists_iicSingleFactorEmbedding_eq e r)
      (W.iicDiagramSingleFactorIso empty e)).symm ≪≫
    (W.boundaryInclusionArrowIsoStratumLatchingMap empty
      (mem_support_of_factors_eq_singleton s.property e)).symm

section

variable [HasColimit (W.boundaryDiagram empty u)]

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_hom_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.right =
      (W.totalObjIsoOfFactorsEqSingleton e).hom := by
  simp only [Arrow.mk_right, stratumLatchingMapArrowIsoBoundaryInclusion, Set.Iic.coe_top,
    Iso.trans_hom, Iso.symm_hom, Arrow.comp_right, Functor.latchingMapArrowIso_inv_right,
    iicDiagramSingleFactorIso_inv_app, boundaryInclusionArrowIsoStratumLatchingMap_inv_right,
    totalObjIsoOfFactorsEqSingleton_hom, Iso.cancel_iso_hom_right]
  -- the two `eqToHom`s compose only after unfolding `iicSingleFactorEmbedding` in their types
  exact eqToHom_trans _ _

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_inv_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.right =
      (W.totalObjIsoOfFactorsEqSingleton e).inv := by
  simp only [Arrow.mk_right, stratumLatchingMapArrowIsoBoundaryInclusion, Set.Iic.coe_top,
    Iso.trans_inv, Iso.symm_inv, Arrow.comp_right,
    boundaryInclusionArrowIsoStratumLatchingMap_hom_right, Functor.latchingMapArrowIso_hom_right,
    Functor.comp_obj, Monotone.functor_obj, iicDiagramSingleFactorIso_hom_app,
    totalObjIsoOfFactorsEqSingleton_inv, Iso.cancel_iso_inv_left]
  -- the two `eqToHom`s compose only after unfolding `iicSingleFactorEmbedding` in their types
  exact eqToHom_trans _ _

/-- On the colimit injection at a boundary stratum `r` of `W` at `u`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion` is the colimit
injection at the image of `r` under `Stratum.singleFactorEmbedding`, as a stratum of `W` strictly
below `s`, after the identification of the objects along `r` and along its image. -/
@[simp]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left (r : W.boundaryStrata empty u) :
    haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.left =
      eqToHom (W.totalObj_eq_of_factors_eq ((Stratum.factors_singleFactorEmbedding e _).trans
          (congrArg Stratum.factors (coe_boundaryStrataOrderIsoIioTop_apply
            (mem_support_of_factors_eq_singleton s.property e) r)))).symm ≫
        colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤)
          ⟨iicSingleFactorEmbedding e
              (boundaryStrataOrderIsoIioTop
                (mem_support_of_factors_eq_singleton s.property e) r).val,
            iicSingleFactorEmbedding_top e ▸ (iicSingleFactorEmbedding e).lt_iff_lt.2
              (boundaryStrataOrderIsoIioTop (mem_support_of_factors_eq_singleton s.property e)
                r).property⟩ := by
  have := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
  have := hasColimit_latchingDiagram_iicDiagram_top
    (mem_support_of_factors_eq_singleton s.property e)
  simp only [Arrow.mk_left, stratumLatchingMapArrowIsoBoundaryInclusion, Set.Iic.coe_top,
    Iso.trans_inv, Iso.symm_inv, Arrow.comp_left,
    ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left_assoc,
    Functor.ι_latchingMapArrowIso_hom_left, Functor.comp_obj, Monotone.functor_obj,
    iicDiagramSingleFactorIso_hom_app]
  -- the two `eqToHom`s compose only after unfolding `iicSingleFactorEmbedding` in their types
  exact eqToHom_trans_assoc _ _ _

/-- `FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
@[simp]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left_assoc (r : W.boundaryStrata empty u)
    {X : C} (h : _ ⟶ X) :
    haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.left ≫ h =
      eqToHom (W.totalObj_eq_of_factors_eq ((Stratum.factors_singleFactorEmbedding e _).trans
          (congrArg Stratum.factors (coe_boundaryStrataOrderIsoIioTop_apply
            (mem_support_of_factors_eq_singleton s.property e) r)))).symm ≫
        colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤)
          ⟨iicSingleFactorEmbedding e
              (boundaryStrataOrderIsoIioTop
                (mem_support_of_factors_eq_singleton s.property e) r).val,
            iicSingleFactorEmbedding_top e ▸ (iicSingleFactorEmbedding e).lt_iff_lt.2
              (boundaryStrataOrderIsoIioTop (mem_support_of_factors_eq_singleton s.property e)
                r).property⟩ ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left e r) h).trans
      (Category.assoc _ _ _)

/-- On the colimit injection at the image under `Stratum.singleFactorEmbedding` of a stratum `j`
of `W` at `u` strictly below the top stratum, the map of latching objects of
`FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion` is the colimit injection at `j` as a
boundary stratum of `W` at `u`, after the identification of the objects along `j` and along its
image. -/
@[simp]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left
    (j : Set.Iio (⊤ : Set.Iic (⟨Stratum.top u,
      top_mem_strata_iff.2 (mem_support_of_factors_eq_singleton s.property e)⟩ :
        W.strata empty u))) :
    haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤)
          ⟨iicSingleFactorEmbedding e j.val,
            iicSingleFactorEmbedding_top e ▸ (iicSingleFactorEmbedding e).lt_iff_lt.2
              j.property⟩ ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.left =
      eqToHom (W.totalObj_eq_of_factors_eq ((Stratum.factors_singleFactorEmbedding e _).trans
          (congrArg Stratum.factors (coe_boundaryStrataOrderIsoIioTop_symm_apply
            (mem_support_of_factors_eq_singleton s.property e) j).symm))) ≫
        colimit.ι (W.boundaryDiagram empty u)
          ((boundaryStrataOrderIsoIioTop
            (mem_support_of_factors_eq_singleton s.property e)).symm j) := by
  have := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
  have := hasColimit_latchingDiagram_iicDiagram_top
    (mem_support_of_factors_eq_singleton s.property e)
  simp only [Functor.comp_obj, Monotone.functor_obj, Set.principalSegIio_apply, Arrow.mk_left,
    stratumLatchingMapArrowIsoBoundaryInclusion, Set.Iic.coe_top, Iso.trans_hom, Iso.symm_hom,
    Arrow.comp_left, Functor.ι_latchingMapArrowIso_inv_left_assoc,
    iicDiagramSingleFactorIso_inv_app, ι_boundaryInclusionArrowIsoStratumLatchingMap_inv_left]
  -- the two `eqToHom`s compose only after unfolding `iicSingleFactorEmbedding` in their types
  exact eqToHom_trans_assoc _ _ _

/-- `FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
@[simp]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left_assoc
    (j : Set.Iio (⊤ : Set.Iic (⟨Stratum.top u,
      top_mem_strata_iff.2 (mem_support_of_factors_eq_singleton s.property e)⟩ :
        W.strata empty u))) {X : C} (h : _ ⟶ X) :
    haveI := hasColimit_latchingDiagram_iicDiagram_of_factors_eq_singleton e
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤)
          ⟨iicSingleFactorEmbedding e j.val,
            iicSingleFactorEmbedding_top e ▸ (iicSingleFactorEmbedding e).lt_iff_lt.2
              j.property⟩ ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.left ≫ h =
      eqToHom (W.totalObj_eq_of_factors_eq ((Stratum.factors_singleFactorEmbedding e _).trans
          (congrArg Stratum.factors (coe_boundaryStrataOrderIsoIioTop_symm_apply
            (mem_support_of_factors_eq_singleton s.property e) j).symm))) ≫
        colimit.ι (W.boundaryDiagram empty u)
          ((boundaryStrataOrderIsoIioTop
            (mem_support_of_factors_eq_singleton s.property e)).symm j) ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left e j) h).trans
      (Category.assoc _ _ _)

end

end SingleFactor

end FlowModule

end SymplecticGeometry

end
