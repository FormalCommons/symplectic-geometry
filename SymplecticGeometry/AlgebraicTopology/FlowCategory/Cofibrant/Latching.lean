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
`s`.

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
* `FlowModule.boundaryStrataOrderIsoIio e`: for a stratum `s` of `W` with the single factor `u`
  (`e : s.val.factors = [u]`), the order isomorphism from the boundary strata of `W` at `u` to
  the strata of `W` strictly below `s`, by `Stratum.singleFactorEmbedding`.
* `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion W empty e`: the latching map of `W` at
  such a stratum `s` is isomorphic as an arrow to `FlowModule.boundaryInclusion W empty u`, by
  `FlowModule.totalObjIsoOfFactorsEqSingleton` (`W.totalObj s ≅ W.obj u`) on targets, and on
  latching objects by the colimit injections
  (`FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left` and its inverse).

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

variable (W empty) in
/-- The boundary inclusion of a flow module `W` at a triple `u` in its support is isomorphic as
an arrow to the latching map of `W` at the top stratum of `u` [Pardon2016, §7.4], by the inverse
of `FlowModule.totalObjTopIso` on targets, and on colimits by the colimit injections along
`FlowModule.boundaryStrataOrderIsoIioTop`
(`FlowModule.ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left` and its inverse). -/
noncomputable def boundaryInclusionArrowIsoStratumLatchingMap
    [HasColimit (W.boundaryDiagram empty u)]
    [HasColimit ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram
      ⊤)] :
    Arrow.mk (W.boundaryInclusion empty u) ≅
      Arrow.mk (W.stratumLatchingMap empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩) :=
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
  [HasColimit ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤)]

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
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).hom.left =
      eqToHom (congrArg W.totalObj (coe_boundaryStrataOrderIsoIioTop_apply hu r).symm) ≫
        colimit.ι
          ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤)
          (boundaryStrataOrderIsoIioTop hu r) :=
  HasColimit.ι_isoOfEquivalence_hom _ _ r

/-- On the colimit injection at a stratum `j` of `W` strictly below the top stratum of `u`, the
inverse map of colimits of `FlowModule.boundaryInclusionArrowIsoStratumLatchingMap` is the
colimit injection at `j` as a boundary stratum, after the identification of the objects along `j`
and along its preimage under `FlowModule.boundaryStrataOrderIsoIioTop`. -/
@[reassoc (attr := simp)]
lemma ι_boundaryInclusionArrowIsoStratumLatchingMap_inv_left
    (j : Set.Iio (⊤ : Set.Iic (⟨Stratum.top u, top_mem_strata_iff.2 hu⟩ : W.strata empty u))) :
    colimit.ι ((W.iicDiagram empty ⟨Stratum.top u, top_mem_strata_iff.2 hu⟩).latchingDiagram ⊤)
          j ≫
        (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).inv.left =
      eqToHom (congrArg W.totalObj (coe_boundaryStrataOrderIsoIioTop_symm_apply hu j).symm) ≫
        colimit.ι (W.boundaryDiagram empty u) ((boundaryStrataOrderIsoIioTop hu).symm j) := by
  rw [← cancel_mono (W.boundaryInclusionArrowIsoStratumLatchingMap empty hu).hom.left]
  simp only [Arrow.mk_left, Category.assoc, Arrow.inv_hom_id_left, Category.comp_id,
    ι_boundaryInclusionArrowIsoStratumLatchingMap_hom_left, eqToHom_trans_assoc]
  rw [← colimit.w _ (eqToHom ((boundaryStrataOrderIsoIioTop hu).apply_symm_apply j).symm),
    eqToHom_map]

end

end Top

/-! ### A stratum with a single factor -/

section SingleFactor

variable {W} {u : Triple P}

/-- A commuting square of maps of `W` between strata of `t` and of `u`, with identifications
of the objects on its sides, in the form that the naturality of a family of `eqToHom` asks. -/
private lemma stratumMap_comp_eqToHom_of_eq {a b : Stratum t} {a' b' : Stratum u} {p : a ≤ b}
    {p' : a' ≤ b'} {e₁ : W.totalObj a = W.totalObj a'} {e₂ : W.totalObj b = W.totalObj b'}
    (H : W.stratumMap p = eqToHom e₁ ≫ W.stratumMap p' ≫ eqToHom e₂.symm) :
    W.stratumMap p ≫ eqToHom e₂ = eqToHom e₁ ≫ W.stratumMap p' := by
  simp [H]

variable {empty} {s : W.strata empty t} (e : s.val.factors = [u])

/-- The image under `Stratum.singleFactorEmbedding` of a boundary stratum of `W` at `u`, as a
stratum of `W` at `t` strictly below `s`. -/
private noncomputable def boundaryStrataToIio (r : W.boundaryStrata empty u) :
    Set.Iio (⊤ : Set.Iic s) :=
  ⟨⟨⟨Stratum.singleFactorEmbedding e r.val, mem_strata_iff.2 fun x hx ↦
        mem_strata_iff.1 (mem_boundaryStrata_iff.1 r.property).1 x
          (by rwa [Stratum.factors_singleFactorEmbedding] at hx)⟩,
      Stratum.singleFactorEmbedding_le e r.val⟩,
    lt_of_le_of_ne le_top fun h ↦ (mem_boundaryStrata_iff.1 r.property).2
      ((Stratum.singleFactorEmbedding e).injective
        ((congrArg (fun x : Set.Iic s ↦ x.val.val) h).trans
          (Stratum.singleFactorEmbedding_top e).symm))⟩

/-- For a stratum `s` of `W` at `t` with the single factor `u`, the boundary strata of `W` at `u`
are order isomorphic to the strata of `W` at `t` strictly below `s`, by
`Stratum.singleFactorEmbedding`. -/
noncomputable def boundaryStrataOrderIsoIio :
    W.boundaryStrata empty u ≃o Set.Iio (⊤ : Set.Iic s) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (boundaryStrataToIio e)
      fun _ _ ↦ (Stratum.singleFactorEmbedding e).le_iff_le)
    fun j ↦ by
      obtain ⟨r, hr⟩ := Stratum.exists_singleFactorEmbedding_eq e j.val.property
      have hrW : r ∈ W.strata empty u := mem_strata_iff.2 fun x hx ↦
        mem_strata_iff.1 j.val.val.property x
          (by rw [← hr, Stratum.factors_singleFactorEmbedding]; exact hx)
      refine ⟨⟨r, mem_boundaryStrata_iff.2 ⟨hrW, ?_⟩⟩, Subtype.ext (Subtype.ext (Subtype.ext hr))⟩
      rintro rfl
      exact j.property.ne
        (Subtype.ext (Subtype.ext (hr.symm.trans (Stratum.singleFactorEmbedding_top e))))

@[simp]
lemma coe_boundaryStrataOrderIsoIio_apply (r : W.boundaryStrata empty u) :
    ((boundaryStrataOrderIsoIio e r).val.val.val : Stratum t) =
      Stratum.singleFactorEmbedding e r.val :=
  (rfl)

variable (W empty) in
/-- The latching map of a flow module `W` at a stratum `s` of `W` at `t` with the single factor
`u` is isomorphic as an arrow to the boundary inclusion of `W` at `u` [Pardon2016, §7.4], by
`FlowModule.totalObjIsoOfFactorsEqSingleton` on targets, and on latching objects by the colimit
injections along `FlowModule.boundaryStrataOrderIsoIio`
(`FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left` and its inverse). -/
noncomputable def stratumLatchingMapArrowIsoBoundaryInclusion
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit (W.boundaryDiagram empty u)] :
    Arrow.mk (W.stratumLatchingMap empty s) ≅ Arrow.mk (W.boundaryInclusion empty u) :=
  Iso.symm <| Arrow.isoMk
    (HasColimit.isoOfEquivalence (boundaryStrataOrderIsoIio e).equivalence
      (NatIso.ofComponents
        (fun r ↦ eqToIso (W.totalObj_eq_of_factors_eq
          (Stratum.factors_singleFactorEmbedding e r.val)))
        fun {_ r₂} f ↦ stratumMap_comp_eqToHom_of_eq
          (e₂ := W.totalObj_eq_of_factors_eq (Stratum.factors_singleFactorEmbedding e r₂.val))
          (W.stratumMap_singleFactorEmbedding e (leOfHom f))))
    (W.totalObjIsoOfFactorsEqSingleton e).symm
    (colimit.hom_ext fun r ↦ by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom,
        HasColimit.ι_isoOfEquivalence_hom_assoc, Functor.ι_latchingMap, ι_boundaryInclusion_assoc,
        Iso.symm_hom]
      exact W.eqToHom_comp_stratumMap_singleFactorEmbedding e r.val _)

section

variable [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
  [HasColimit (W.boundaryDiagram empty u)]

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_hom_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.right =
      (W.totalObjIsoOfFactorsEqSingleton e).hom := by
  simp [stratumLatchingMapArrowIsoBoundaryInclusion]

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_inv_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.right =
      (W.totalObjIsoOfFactorsEqSingleton e).inv := by
  simp [stratumLatchingMapArrowIsoBoundaryInclusion]

/-- On the colimit injection at a boundary stratum `r` of `W` at `u`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion` is the colimit
injection at the image of `r` under `FlowModule.boundaryStrataOrderIsoIio`, after the
identification of the objects along `r` and along its image. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left (r : W.boundaryStrata empty u) :
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.left =
      eqToHom (W.totalObj_eq_of_factors_eq ((congrArg Stratum.factors
          (coe_boundaryStrataOrderIsoIio_apply e r)).trans
            (Stratum.factors_singleFactorEmbedding e r.val))).symm ≫
        colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) (boundaryStrataOrderIsoIio e r) :=
  HasColimit.ι_isoOfEquivalence_hom _ _ r

/-- On the colimit injection at a stratum `j` of `W` at `t` strictly below `s`, the map of
latching objects of `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion` is the colimit
injection at the boundary stratum of `W` at `u` that `FlowModule.boundaryStrataOrderIsoIio`
sends to `j`, after the identification of the objects along `j` and along that stratum. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_hom_left (j : Set.Iio (⊤ : Set.Iic s)) :
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.left =
      eqToHom (W.totalObj_eq_of_factors_eq (s := j.val.val.val)
          (s' := ((boundaryStrataOrderIsoIio e).symm j).val) (by
            conv_lhs => rw [← (boundaryStrataOrderIsoIio e).apply_symm_apply j]
            rw [coe_boundaryStrataOrderIsoIio_apply, Stratum.factors_singleFactorEmbedding])) ≫
        colimit.ι (W.boundaryDiagram empty u) ((boundaryStrataOrderIsoIio e).symm j) := by
  rw [← cancel_mono (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.left,
    Category.assoc, Category.assoc, ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left,
    eqToHom_trans_assoc, ← colimit.w ((W.iicDiagram empty s).latchingDiagram ⊤)
      (eqToHom ((boundaryStrataOrderIsoIio e).apply_symm_apply j).symm), eqToHom_map]
  simp

end

end SingleFactor

end FlowModule

end SymplecticGeometry

end
