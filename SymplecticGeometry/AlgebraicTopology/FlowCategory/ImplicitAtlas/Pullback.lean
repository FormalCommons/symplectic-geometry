/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Map
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.CastDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Transport
import SymplecticGeometry.Order.Interval.Set.OrderIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Prod
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.TopStratum
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.TopStratum
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Prod

/-!
# Pullback of an implicit atlas on a flow category diagram

An implicit atlas `𝒜` on a flow category diagram `D` over `Z` [Pardon2016, Definition 7.2.4]
gives, for a map `f : Y ⟶ Z`, atlases over the strata of the pullback diagram `D.pullback f`:
over a stratum, the atlas of `𝒜` over its image. This file builds these atlases with their
stratifications and orientation data, checks the conditions that an implicit atlas on the pullback
asks of them, and constructs the isomorphism that its product compatibility asks for. It also
identifies the atlases of `𝒜` over two equal strata (`stratCongrIso`).

## Main definitions

* `FlowModule.strataPullbackAtlasIndexEquiv s Abar`: for a stratum `s` of a pullback, the
  equivalence of its index set with that of its image under `FlowModule.strataPullbackOrderIso`;
  this image and `FlowModule.iicPullbackOrderIso` keep the atlas dimension
  (`FlowModule.atlasDim_strataPullbackOrderIso`, `FlowModule.atlasDim_iicPullbackOrderIso`).
* `FlowCategoryDiagram.ImplicitAtlas.pullbackAtlas 𝒜 f s`, `pullbackStrat` and
  `pullbackOrientation`: for a map `f : Y ⟶ Z` and a stratum `s` of `D.pullback f`, the atlas, its
  cell-like stratification and its orientation data over `s`, those of `𝒜` over the image of `s`
  (`FlowModule.strataPullbackOrderIso`) relabelled along `FlowModule.strataPullbackAtlasIndexEquiv`,
  with their poset changed along `FlowModule.iicPullbackOrderIso` and moved to the closed stratum
  of `s` along `pullbackHomeomorph`. They satisfy the conditions of an implicit atlas on
  `D.pullback f` over each stratum (`baseStratum_pullbackStrat`,
  `isCornerChartedOn_regLocus_pullback`, `pullbackOrientation_model`).
* `FlowCategoryDiagram.ImplicitAtlas.pullbackIsoProd 𝒜 f h s₁ s₂`: for a product map `h` of the
  generators of `D.pullback f` and strata `s₁`, `s₂` of the pullback, the isomorphism that the third
  compatibility `isoProd` asks for, with its covering condition
  (`iUnion_footprint_pullback_prodInclusion`) and its order isomorphism
  (`pullbackIsoProd_orderIso`). It is `𝒜.isoProd (h.map f)` carried along `pullbackStratIso`,
  which identifies the atlas of the pullback over a stratum with that of `𝒜` over its image,
  relabelled and transported, and along `stratCongrIso`, which identifies the atlases of `𝒜` over
  two equal strata, here the image of the product stratum and the product of the images
  (`FlowModule.strataPullbackOrderIso_strataProdMk`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Set TauCeti TauCeti.ImplicitAtlasWithBoundary TensorProduct

universe w v u

namespace SymplecticGeometry

/-! ### The atlas dimension along the strata of a pullback -/

namespace FlowModule

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] {f : Y ⟶ Z} {W : FlowModule P C} {empty : C → Prop}
  {t : Triple (P.pullback f)} (s : (W.pullback f).strata empty t)

variable (Abar : Triple P → Type*) in
/-- The identification of index sets `Stratum.atlasIndex.mapEquiv` at a stratum `s` of the
pullback, with its target written as the index set over the image of `s` under
`FlowModule.strataPullbackOrderIso`. The two targets are the same type, but only once
`FlowModule.strataPullbackOrderIso` is unfolded, so the relabellings of the atlases over that
image are stated along this equivalence. -/
def strataPullbackAtlasIndexEquiv :
    Stratum.atlasIndex (fun u ↦ Abar (u.map f)) s.val ≃
      Stratum.atlasIndex Abar (W.strataPullbackOrderIso f empty t s).val :=
  Stratum.atlasIndex.mapEquiv f Abar s.val

variable (Abar : Triple P → Type*) in
lemma strataPullbackAtlasIndexEquiv_def :
    strataPullbackAtlasIndexEquiv s Abar = Stratum.atlasIndex.mapEquiv f Abar s.val :=
  (rfl)

/-- The atlas dimension of the image of a stratum `s` of the pullback under
`FlowModule.strataPullbackOrderIso` is that of `s`. -/
lemma atlasDim_strataPullbackOrderIso :
    (W.strataPullbackOrderIso f empty t s).val.atlasDim = s.val.atlasDim := by
  rw [coe_strataPullbackOrderIso_apply, Stratum.atlasDim_map]

/-- The order isomorphism `FlowModule.iicPullbackOrderIso s` keeps the atlas dimension. -/
lemma atlasDim_iicPullbackOrderIso (r : Iic s) :
    (iicPullbackOrderIso s r).val.val.atlasDim = r.val.val.atlasDim := by
  rw [coe_coe_iicPullbackOrderIso_apply, Stratum.atlasDim_map]

omit s in
variable (Abar : Triple P → Type*) in
/-- Taking images of indices under `f` turns the inclusion of index sets along a face map `h`
of the pullback into that along `h.map f`, up to the equality of the strata below
(`FlowModule.strataPullbackOrderIso_face`), as `Stratum.atlasIndex.mapEquiv_faceInclusion`
says of `Stratum.atlasIndex.mapEquiv`. -/
lemma strataPullbackAtlasIndexEquiv_faceInclusion {t t' : Triple (P.pullback f)} {n : ℕ}
    (h : t.IsFace n t') (s : (W.pullback f).strata empty t')
    (a : Stratum.atlasIndex (fun u ↦ Abar (u.map f)) s.val) :
    Stratum.atlasIndex.faceInclusion Abar (h.map f) _ (strataPullbackAtlasIndexEquiv s Abar a) ≍
      strataPullbackAtlasIndexEquiv ⟨s.val.face h, face_mem_strata h s.prop⟩ Abar
        (Stratum.atlasIndex.faceInclusion _ h s.val a) :=
  (Stratum.atlasIndex.mapEquiv_faceInclusion h s.val a).symm

end FlowModule

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{w}}

namespace ImplicitAtlas

/-! ### The atlases over equal strata -/

section congr

variable {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) {t : Triple D.P} {x y : D.strata t} (hxy : x = y)
  {B : Type*} [DecidableEq B] {g : B ↪ Stratum.atlasIndex 𝒜.Abar x.val}
  {g' : B ↪ Stratum.atlasIndex 𝒜.Abar y.val}

omit [DecidableEq B] in
open Classical in
include hxy in
/-- For equal strata `x = y`, and embeddings `g`, `g'` of a type `B` into their index sets that
agree up to the equality of the index sets, the regular footprints of the atlas over `y` at the
images `g' I` cover its closed stratum if those of the atlas over `x` at the images `g I` cover
that of `x`. -/
theorem iUnion_footprint_congr (hg : ∀ b, g b ≍ g' b)
    (hc : ⋃ I : Finset B, (𝒜.atlas t x).footprint (I.map g) = univ) :
    ⋃ I : Finset B, (𝒜.atlas t y).footprint (I.map g') = univ := by
  subst hxy
  obtain rfl : g = g' := Function.Embedding.ext fun b ↦ eq_of_heq (hg b)
  exact hc

open Classical in
/-- **The atlases over equal strata.** For equal strata `x = y` of `D` at `t`, and embeddings `g`,
`g'` of a type `B` into their index sets that agree up to the equality of the index sets, the
cell-like stratified atlas over `x` relabelled along `g` and transported to the closed stratum of
`y` along `Homeomorph.setCongr` is isomorphic to the atlas over `y` relabelled along `g'`. The two
sides are not equal as terms, since the types of the atlases over `x` and `y` differ; their order
isomorphism is `Set.orderIsoOfEq` (`stratCongrIso_orderIso`). -/
noncomputable def stratCongrIso (hg : ∀ b, g b ≍ g' b)
    (hc : ⋃ I : Finset B, (𝒜.atlas t x).footprint (I.map g) = univ) :
    (((𝒜.strat t x).relabel g hc).transport
        (Homeomorph.setCongr (congrArg (D.stratum t ⁻¹' Iic ·) hxy))
        (closedStratumBoundary_eq_preimage_setCongr hxy)).Iso
      ((𝒜.strat t y).relabel g' (𝒜.iUnion_footprint_congr hxy hg hc)) := by
  subst hxy
  obtain rfl : g = g' := Function.Embedding.ext fun b ↦ eq_of_heq (hg b)
  exact (CellLikeStratification.Iso.transportCongr _ _ _
    (Homeomorph.ext fun _ ↦ rfl : _ = Homeomorph.refl _) rfl).trans
    (CellLikeStratification.Iso.ofEq (CellLikeStratification.transport_refl _))

open Classical in
/-- The order isomorphism of `stratCongrIso` is the identification of the strata below `x` with
those below `y`. -/
theorem stratCongrIso_orderIso (hg : ∀ b, g b ≍ g' b)
    (hc : ⋃ I : Finset B, (𝒜.atlas t x).footprint (I.map g) = univ) :
    (𝒜.stratCongrIso hxy hg hc).orderIso = Set.orderIsoOfEq _ _ (congrArg Iic hxy) := by
  subst hxy
  obtain rfl : g = g' := Function.Embedding.ext fun b ↦ eq_of_heq (hg b)
  unfold stratCongrIso
  dsimp only
  apply (CellLikeStratification.Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _)
    (CellLikeStratification.Iso.transportCongr_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (CellLikeStratification.Iso.ofEq_orderIso _).trans
  exact OrderIso.ext (funext fun r ↦ Subtype.ext (by simp))

end congr

/-! ### The atlases of the pullback over each stratum -/

section pullback

open FlowModule (strataPullbackAtlasIndexEquiv atlasDim_strataPullbackOrderIso
  atlasDim_iicPullbackOrderIso)

variable {Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t : Triple (D.pullback f).P}
  (s : (D.pullback f).strata t)

open Classical in
/-- The regular footprints of the atlas of `𝒜` over the image `s'` of a stratum `s` of the
pullback cover its base at the finite sets of indices of the pullback over `s`, which
`strataPullbackAtlasIndexEquiv` identifies with the indices of `𝒜` over `s'`. -/
lemma iUnion_footprint_pullback :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val),
      (𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).footprint
        (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding) = univ :=
  ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _)

open Classical in
/-- The **atlas of the pullback** of `𝒜` along `f` over a stratum `s` of `D.pullback f` at `t`:
the atlas of `𝒜` over the image `s'` of `s` (`FlowModule.strataPullbackOrderIso`), relabelled
along the identification `strataPullbackAtlasIndexEquiv` of the index sets, with its dimension
`atlasDim s'` written as `atlasDim s` (`Stratum.atlasDim_map`), and transported to the closed
stratum of `s` along the inverse of `pullbackHomeomorph s`, which keeps each point. -/
@[reducible, expose]
noncomputable def pullbackAtlas :
    ImplicitAtlasWithBoundary
      (fun a ↦ 𝒜.Γ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun a ↦ 𝒜.E (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun a ↦ 𝒜.ρ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding a))
      (fun I ↦ 𝒜.T (t.map f) (D.X.strataPullbackOrderIso f _ t s)
        (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding))
      (TauCeti.ImplicitAtlas.relabelAct (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding
        (𝒜.act (t.map f) (D.X.strataPullbackOrderIso f _ t s)))
      ((D.pullback f).stratum t ⁻¹' Iic s) (closedStratumBoundary s) s.val.atlasDim :=
  (((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).castDim (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackAtlas_def :
    𝒜.pullbackAtlas f s =
      (((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The **cell-like stratification of the atlas of the pullback** over a stratum `s`: that of `𝒜`
over the image `s'` of `s`, relabelled as the atlas is, with its poset of strata below `s'`
replaced by that of the strata below `s` along `FlowModule.iicPullbackOrderIso s`, and carried
along the change of dimension and the transport of `pullbackAtlas`. -/
@[reducible, expose]
noncomputable def pullbackStrat :
    (𝒜.pullbackAtlas f s).CellLikeStratification (Iic s) (fun r ↦ r.val.val.atlasDim)
      (LowerSet.Iio ⊤) :=
  ((((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
      (atlasDim_iicPullbackOrderIso s)
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
      (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackStrat_def :
    𝒜.pullbackStrat f s =
      ((((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
          (atlasDim_iicPullbackOrderIso s)
          (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The **orientation data of the atlas of the pullback** over a stratum `s`: those of `𝒜` over
the image of `s`, carried along the relabelling, the change of poset, the change of dimension and
the transport of `pullbackStrat`. -/
@[expose]
noncomputable def pullbackOrientation : (𝒜.pullbackStrat f s).Orientation k :=
  ((((𝒜.orientation (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
      (atlasDim_iicPullbackOrderIso s)
      (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
      (atlasDim_strataPullbackOrderIso s)).transport
    (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)

open Classical in
lemma pullbackOrientation_def :
    𝒜.pullbackOrientation f s =
      ((((𝒜.orientation (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
          (atlasDim_iicPullbackOrderIso s)
          (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top])).castDim
          (atlasDim_strataPullbackOrderIso s)).transport
        (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s) :=
  (rfl)

open Classical in
/-- The base stratification of `pullbackStrat` is the stratification of the closed stratum of `s`
by the strata of `D.pullback f`. -/
theorem baseStratum_pullbackStrat :
    (𝒜.pullbackStrat f s).baseStratum = (Iic s).restrictPreimage ((D.pullback f).stratum t) := by
  ext y : 1
  rw [pullbackStrat_def, CellLikeStratification.baseStratum_transport,
    CellLikeStratification.baseStratum_castDim, CellLikeStratification.baseStratum_comap,
    CellLikeStratification.baseStratum_relabel, 𝒜.baseStratum_strat, Homeomorph.symm_symm,
    restrictPreimage_pullbackHomeomorph_apply, OrderIso.symm_apply_apply]

open Classical in
/-- The regular loci of the atlas of the pullback have corner charts for `pullbackStrat`: those of
the atlas of `𝒜` over the image of `s`. -/
theorem isCornerChartedOn_regLocus_pullback
    (I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)) :
    IsCornerChartedOn ((𝒜.pullbackStrat f s).stratum I) ((𝒜.pullbackAtlas f s).regLocus I)
      ((𝒜.pullbackAtlas f s).regLocusDim I) := by
  rw [pullbackStrat_def, CellLikeStratification.stratum_transport, pullbackAtlas_def,
    regLocusDim_transport, toCore_transport, ImplicitAtlas.Core.regLocus_transport,
    CellLikeStratification.isCornerChartedOn_regLocus_castDim_iff,
    CellLikeStratification.isCornerChartedOn_stratum_comap_iff,
    CellLikeStratification.isCornerChartedOn_regLocus_relabel_iff]
  exact 𝒜.isCornerChartedOn_regLocus _ _ _

open Classical in
/-- At the top stratum, the orientation data `pullbackOrientation` are those of the model, as
those of `𝒜` are. -/
theorem pullbackOrientation_model :
    (𝒜.pullbackOrientation f s).IsModelAt (atlasDim_top s) := by
  -- the model condition of `𝒜` at the top stratum, read at the image of the top stratum of the
  -- strata below `s`, which is the top stratum only up to `map_top`
  have key : ∀ (r : Iic (D.X.strataPullbackOrderIso f _ t s)) (_ : r = ⊤)
      (hr : r.val.val.atlasDim = (D.X.strataPullbackOrderIso f _ t s).val.atlasDim),
      (𝒜.orientation (t.map f) _).IsModelAt hr := by
    rintro r rfl _
    exact 𝒜.orientation_model _ _
  have hd := (atlasDim_iicPullbackOrderIso s ⊤).trans
    ((atlasDim_top s).trans (atlasDim_strataPullbackOrderIso s).symm)
  have h := (((key _ (map_top _) hd).relabel
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding (𝒜.iUnion_footprint_pullback f s)).comap
    (FlowModule.iicPullbackOrderIso s) (atlasDim_iicPullbackOrderIso s)
    (by rw [LowerSet.coe_Iio, LowerSet.coe_Iio, OrderIso.preimage_Iio_top]) (t' := ⊤)
    ((atlasDim_top s).trans (atlasDim_strataPullbackOrderIso s).symm)).castDim
    (atlasDim_strataPullbackOrderIso s)
  exact (CellLikeStratification.Orientation.isModelAt_iff _ _).2 <|
    ((CellLikeStratification.Orientation.isModelAt_iff _ _).1 h).imp fun b hb I ↦
      (CellLikeStratification.Orientation.normalIso_transport_eq_iff _ _ _ _ _ _).2 (hb I)

open Classical CellLikeStratification in
/-- The cell-like stratified atlas of the pullback over a stratum `s` is isomorphic to that of `𝒜`
over the image of `s`, relabelled along `strataPullbackAtlasIndexEquiv` and transported to the
closed stratum of `s`: the change of dimension and the change of poset of `pullbackStrat` are
undone (`CellLikeStratification.castDimIso`, `CellLikeStratification.comapIso`). Its order
isomorphism is `FlowModule.iicPullbackOrderIso s` (`pullbackStratIso_orderIso`). -/
noncomputable def pullbackStratIso :
    (𝒜.pullbackStrat f s).Iso
      (((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).transport (pullbackHomeomorph s).symm
        (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)) :=
  ((castDimIso _ _).trans (comapIso _ _ _ _)).transport _ _ _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of `pullbackStratIso s` is `FlowModule.iicPullbackOrderIso s`. -/
theorem pullbackStratIso_orderIso :
    (𝒜.pullbackStratIso f s).orderIso = FlowModule.iicPullbackOrderIso s := by
  rw [pullbackStratIso, transport_orderIso, trans_orderIso, castDimIso_orderIso,
    comapIso_orderIso, OrderIso.refl_trans]

end pullback

/-! ### The third compatibility of the pullback -/

section pullbackProd

open FlowModule (strataPullbackAtlasIndexEquiv)

variable {Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t t₁ t₂ : Triple (D.pullback f).P}
  (h : t.IsProd t₁ t₂) (s₁ : (D.pullback f).strata t₁) (s₂ : (D.pullback f).strata t₂)

open Classical in
/-- The regular footprints of the atlas of `𝒜` over the product, along `h.map f`, of the images
of `s₁` and `s₂` cover its closed stratum at the finite sets of indices of the pullback over `s₁`
and `s₂`. -/
lemma iUnion_footprint_prodInclusion_map_pullback :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₁.val ⊕
        Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₂.val),
      (𝒜.atlas _ (FlowModule.strataProdMk (h.map f) (D.X.strataPullbackOrderIso f _ t₁ s₁)
          (D.X.strataPullbackOrderIso f _ t₂ s₂))).footprint
        (I.map (((strataPullbackAtlasIndexEquiv s₁ 𝒜.Abar).toEmbedding.sumMap
          (strataPullbackAtlasIndexEquiv s₂ 𝒜.Abar).toEmbedding).trans
          (Stratum.atlasIndex.prodInclusion 𝒜.Abar (h.map f) _ _))) = univ := by
  have h𝒜 := (((𝒜.atlas _ _).relabel _ (𝒜.iUnion_footprint_prodInclusion (h.map f)
      (D.X.strataPullbackOrderIso f _ t₁ s₁) (D.X.strataPullbackOrderIso f _ t₂ s₂))).toCore
    ).iUnion_footprint_map_of_surjective
      ((strataPullbackAtlasIndexEquiv s₁ 𝒜.Abar).sumCongr
        (strataPullbackAtlasIndexEquiv s₂ 𝒜.Abar)).toEmbedding (Equiv.surjective _)
  simp only [toCore_relabel, ImplicitAtlas.Core.footprint_relabel, Finset.map_map] at h𝒜
  exact h𝒜

open Classical in
/-- The regular footprints of the atlas of `𝒜` over the image of the product stratum
`FlowModule.strataProdMk h s₁ s₂` of the pullback, relabelled along `strataPullbackAtlasIndexEquiv`,
cover its closed stratum at the finite sets of indices over `s₁` and `s₂`: the image is the product
stratum along `h.map f` of the images of `s₁` and `s₂`
(`FlowModule.strataPullbackOrderIso_strataProdMk`), where
`iUnion_footprint_prodInclusion_map_pullback` applies. -/
lemma iUnion_footprint_relabel_pullback_prodInclusion :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₁.val ⊕
        Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₂.val),
      ((𝒜.atlas (t.map f)
          (D.X.strataPullbackOrderIso f _ t (FlowModule.strataProdMk h s₁ s₂))).relabel _
          (𝒜.iUnion_footprint_pullback f (FlowModule.strataProdMk h s₁ s₂))).footprint
        (I.map (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val)) = univ := by
  simpa only [footprint_relabel, Finset.map_map] using
    𝒜.iUnion_footprint_congr (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm
      (fun x ↦ by exact (Stratum.atlasIndex.mapEquiv_prodInclusion h s₁.val s₂.val x).symm)
      (iUnion_footprint_prodInclusion_map_pullback 𝒜 f h s₁ s₂)

open Classical in
/-- For a product map `h` and strata `s₁`, `s₂` of the pullback, the regular footprints of the atlas
of the pullback over `FlowModule.strataProdMk h s₁ s₂` at the finite sets of indices over `s₁` and
`s₂` cover its closed stratum: the covering condition of the third compatibility of the pullback. -/
lemma iUnion_footprint_pullback_prodInclusion :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₁.val ⊕
        Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s₂.val),
      (𝒜.pullbackAtlas f (FlowModule.strataProdMk h s₁ s₂)).footprint
        (I.map (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val)) = univ := by
  rw [pullbackAtlas_def]
  refine iUnion_footprint_transport_map _ _ ?_ _ _
  rw [footprint_castDim]
  exact iUnion_footprint_relabel_pullback_prodInclusion 𝒜 f h s₁ s₂

/-- The closed stratum of `Stratum.prod (h.map f)` of the images of `s₁`, `s₂` in `D`, identified
with the closed stratum of the product stratum of the pullback. -/
private noncomputable abbrev prodPullbackHomeomorph :
    (D.stratum (t.map f) ⁻¹' Iic (FlowModule.strataProdMk (h.map f)
        (D.X.strataPullbackOrderIso f _ t₁ s₁) (D.X.strataPullbackOrderIso f _ t₂ s₂))) ≃ₜ
      ((D.pullback f).stratum t ⁻¹' Iic (FlowModule.strataProdMk h s₁ s₂)) :=
  (Homeomorph.setCongr (congrArg (D.stratum (t.map f) ⁻¹' Iic ·)
    (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm)).trans
    (pullbackHomeomorph _).symm

/-- `prodPullbackHomeomorph` carries the boundaries of the two closed strata onto each other. -/
private lemma boundary_eq_preimage_prodPullbackHomeomorph :
    closedStratumBoundary (FlowModule.strataProdMk (h.map f)
        (D.X.strataPullbackOrderIso f _ t₁ s₁) (D.X.strataPullbackOrderIso f _ t₂ s₂)) =
      prodPullbackHomeomorph f h s₁ s₂ ⁻¹'
        closedStratumBoundary (FlowModule.strataProdMk h s₁ s₂) :=
  (closedStratumBoundary_eq_preimage_setCongr
    (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm).trans
    (congrArg (Homeomorph.setCongr (congrArg (D.stratum (t.map f) ⁻¹' Iic ·)
      (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm) ⁻¹' ·)
      (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm _))

open Classical CellLikeStratification in
/-- The first step of `pullbackIsoProd`: the product of the atlases of the pullback over `s₁` and
`s₂`, transported along the product map of the pullback, is isomorphic to the product of the
atlases of `𝒜` over the images of `s₁` and `s₂`, relabelled, transported along the product map of
`D` along `h.map f` and then to the closed stratum of the product stratum of the pullback. -/
private noncomputable def pullbackIsoProdAux₁ :
    (((𝒜.pullbackStrat f s₁).prod (𝒜.pullbackStrat f s₂)).transport
        ((D.pullback f).prodHomeomorph h s₁ s₂)
        ((D.pullback f).boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).Iso
      (((((𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₁)).prod
          ((𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₂))).transport
          (D.prodHomeomorph (h.map f) _ _)
          (D.boundary_prod_eq_preimage_prodHomeomorph (h.map f) _ _)).transport
        (prodPullbackHomeomorph f h s₁ s₂)
        (boundary_eq_preimage_prodPullbackHomeomorph f h s₁ s₂)) :=
  let R₁ := (𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₁)
  let R₂ := (𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₂)
  have hb₁ := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s₁
  have hb₂ := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s₂
  have hp := (D.pullback f).boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂
  have hP' := D.boundary_prod_eq_preimage_prodHomeomorph (h.map f)
    (D.X.strataPullbackOrderIso f _ t₁ s₁) (D.X.strataPullbackOrderIso f _ t₂ s₂)
  have hq := boundary_eq_preimage_prodPullbackHomeomorph f h s₁ s₂
  have hπ : closedStratumBoundary (D.X.strataPullbackOrderIso f _ t₁ s₁) ×ˢ univ ∪
      univ ×ˢ closedStratumBoundary (D.X.strataPullbackOrderIso f _ t₂ s₂) =
      (pullbackHomeomorph s₁).symm.prodCongr (pullbackHomeomorph s₂).symm ⁻¹'
        (closedStratumBoundary s₁ ×ˢ univ ∪ univ ×ˢ closedStratumBoundary s₂) := by
    rw [hb₁, hb₂]
    ext
    simp
  have he : ((pullbackHomeomorph s₁).symm.prodCongr (pullbackHomeomorph s₂).symm).trans
      ((D.pullback f).prodHomeomorph h s₁ s₂) =
      (D.prodHomeomorph (h.map f) _ _).trans (prodPullbackHomeomorph f h s₁ s₂) :=
    pullbackHomeomorph_symm_prodCongr_trans_prodHomeomorph h s₁ s₂
  (((𝒜.pullbackStratIso f s₁).prod (𝒜.pullbackStratIso f s₂)).transport _ hp hp).trans <|
    ((prodTransportIso R₁ R₂ _ _ hb₁ hb₂ hπ).transport _ hp hp).trans <|
    (Iso.ofEq (CellLikeStratification.transport_trans (R₁.prod R₂) _ hπ _ hp)).trans <|
    (Iso.transportCongr (R₁.prod R₂) _ _ he (hP'.trans (congrArg (_ ⁻¹' ·) hq))).trans <|
    Iso.ofEq (CellLikeStratification.transport_trans (R₁.prod R₂) _ hP' _ hq).symm

open Classical CellLikeStratification in
/-- The second step of `pullbackIsoProd`: the third compatibility of `𝒜` along `h.map f`, with the
relabellings of the two factors moved onto the atlas over the product stratum. -/
private noncomputable def pullbackIsoProdAux₂ :
    (((((𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₁)).prod
          ((𝒜.strat _ _).relabel _ (𝒜.iUnion_footprint_pullback f s₂))).transport
          (D.prodHomeomorph (h.map f) _ _)
          (D.boundary_prod_eq_preimage_prodHomeomorph (h.map f) _ _)).transport
        (prodPullbackHomeomorph f h s₁ s₂)
        (boundary_eq_preimage_prodPullbackHomeomorph f h s₁ s₂)).Iso
      (((𝒜.strat _ _).relabel _ (iUnion_footprint_prodInclusion_map_pullback 𝒜 f h s₁ s₂)).transport
        (prodPullbackHomeomorph f h s₁ s₂)
        (boundary_eq_preimage_prodPullbackHomeomorph f h s₁ s₂)) :=
  have hm₁ := 𝒜.iUnion_footprint_pullback f s₁
  have hm₂ := 𝒜.iUnion_footprint_pullback f s₂
  have hprod := iUnion_footprint_map_sumMap_eq_univ _ _ _ _ hm₁ hm₂
  have hP' := D.boundary_prod_eq_preimage_prodHomeomorph (h.map f)
    (D.X.strataPullbackOrderIso f _ t₁ s₁) (D.X.strataPullbackOrderIso f _ t₂ s₂)
  have hq := boundary_eq_preimage_prodPullbackHomeomorph f h s₁ s₂
  have hc := ((𝒜.atlas _ _).prod (𝒜.atlas _ _)).iUnion_footprint_transport_map _ hprod _ hP'
  ((((relabelProdIso _ _ (𝒜.strat _ _) (𝒜.strat _ _) hm₁ hm₂ hprod).symm.transport
      _ hP' hP').transport _ hq hq).trans <|
    ((Iso.ofEq (transport_relabel ((𝒜.strat _ _).prod (𝒜.strat _ _)) _ hprod _ hP')).transport
      _ hq hq).trans <|
    (((𝒜.isoProd (h.map f) _ _).relabel _ hc).transport _ hq hq).trans <|
    ((𝒜.strat _ _).relabelRelabelIso _ _ (𝒜.iUnion_footprint_prodInclusion (h.map f) _ _)
      ((𝒜.isoProd (h.map f) _ _).toIso.iUnion_footprint_eq_univ hc)).transport _ hq hq)

open Classical CellLikeStratification in
/-- **The third compatibility of the pullback.** For a product map `h : t.IsProd t₁ t₂` of the
generators of `D.pullback f` and strata `s₁`, `s₂` of the pullback, the product of the cell-like
stratified atlases of the pullback over `s₁` and `s₂`, transported along the product map
`(D.pullback f).prodHomeomorph h s₁ s₂`, is isomorphic to the atlas of the pullback over the
product stratum relabelled along `Stratum.atlasIndex.prodInclusion`. It is the third compatibility
`𝒜.isoProd (h.map f)` of `𝒜`, relabelled along `strataPullbackAtlasIndexEquiv` and carried
along the identifications of the closed strata of the pullback with those of `D`; its order
isomorphism is given by `pullbackIsoProd_orderIso`. -/
noncomputable def pullbackIsoProd :
    (((𝒜.pullbackStrat f s₁).prod (𝒜.pullbackStrat f s₂)).transport
        ((D.pullback f).prodHomeomorph h s₁ s₂)
        ((D.pullback f).boundary_prod_eq_preimage_prodHomeomorph h s₁ s₂)).Iso
      ((𝒜.pullbackStrat f (FlowModule.strataProdMk h s₁ s₂)).relabel
        (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val)
        (𝒜.iUnion_footprint_pullback_prodInclusion f h s₁ s₂)) :=
  have hs := (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm
  have hb := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm
    (FlowModule.strataProdMk h s₁ s₂)
  have hm := 𝒜.iUnion_footprint_pullback f (FlowModule.strataProdMk h s₁ s₂)
  have hι := iUnion_footprint_relabel_pullback_prodInclusion 𝒜 f h s₁ s₂
  ((pullbackIsoProdAux₁ 𝒜 f h s₁ s₂).trans (pullbackIsoProdAux₂ 𝒜 f h s₁ s₂)).trans <|
    (Iso.ofEq (CellLikeStratification.transport_trans _ _
      (closedStratumBoundary_eq_preimage_setCongr hs) (pullbackHomeomorph _).symm hb).symm).trans <|
    ((𝒜.stratCongrIso hs
      (fun x ↦ by exact (Stratum.atlasIndex.mapEquiv_prodInclusion h s₁.val s₂.val x).symm)
      (iUnion_footprint_prodInclusion_map_pullback 𝒜 f h s₁ s₂)).transport _ hb hb).trans <|
    (((𝒜.strat _ _).relabelRelabelIso _ (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val)
      hm hι).symm.transport _ hb hb).trans <|
    (Iso.ofEq (transport_relabel ((𝒜.strat _ _).relabel _ hm)
      (Stratum.atlasIndex.prodInclusion _ h s₁.val s₂.val) hι _ hb)).trans <|
    (𝒜.pullbackStratIso f _).symm.relabel _ _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the first step of `pullbackIsoProd`. -/
private theorem pullbackIsoProdAux₁_orderIso :
    (pullbackIsoProdAux₁ 𝒜 f h s₁ s₂).orderIso =
      (FlowModule.iicPullbackOrderIso s₁).prodCongr (FlowModule.iicPullbackOrderIso s₂) := by
  unfold pullbackIsoProdAux₁
  beta_reduce
  simp only [trans_orderIso, transport_orderIso, prod_orderIso, pullbackStratIso_orderIso,
    prodTransportIso_orderIso]
  refine (congrArg (OrderIso.trans _) ?_).trans (OrderIso.trans_refl _)
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportCongr_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  exact ofEq_orderIso _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the second step of `pullbackIsoProd`. -/
private theorem pullbackIsoProdAux₂_orderIso :
    (pullbackIsoProdAux₂ 𝒜 f h s₁ s₂).orderIso = (𝒜.isoProd (h.map f) _ _).orderIso := by
  unfold pullbackIsoProdAux₂
  beta_reduce
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans ((transport_orderIso ..).trans
    ((symm_orderIso _).trans ((congrArg OrderIso.symm (relabelProdIso_orderIso ..)).trans
      (OrderIso.symm_refl _)))))).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans (ofEq_orderIso _))).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans (relabel_orderIso ..))).trans
  apply (congrArg (OrderIso.trans _ ·) ((transport_orderIso ..).trans
    (relabelRelabelIso_orderIso ..))).trans
  exact OrderIso.trans_refl _

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of the third compatibility of the pullback is that of `𝒜` along
`h.map f`, read through `FlowModule.iicPullbackOrderIso` on both sides and the identification of
the strata below the two equal product strata of `D`. -/
theorem pullbackIsoProd_orderIso :
    (𝒜.pullbackIsoProd f h s₁ s₂).orderIso =
      ((FlowModule.iicPullbackOrderIso s₁).prodCongr (FlowModule.iicPullbackOrderIso s₂)).trans
        ((𝒜.isoProd (h.map f) _ _).orderIso.trans
          ((Set.orderIsoOfEq _ _ (congrArg Iic
            (FlowModule.strataPullbackOrderIso_strataProdMk h s₁ s₂).symm)).trans
            (FlowModule.iicPullbackOrderIso _).symm)) := by
  unfold pullbackIsoProd
  beta_reduce
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((trans_orderIso _ _).trans
    (congrArg₂ OrderIso.trans (pullbackIsoProdAux₁_orderIso ..)
      (pullbackIsoProdAux₂_orderIso ..)))).trans
  apply (OrderIso.trans_assoc _ _ _).trans
  refine congrArg (OrderIso.trans _) (congrArg (OrderIso.trans _) ?_)
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
    (stratCongrIso_orderIso ..))).trans
  refine congrArg (OrderIso.trans _) ?_
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans ((symm_orderIso _).trans
    ((congrArg OrderIso.symm (relabelRelabelIso_orderIso ..)).trans (OrderIso.symm_refl _))))).trans
  apply (OrderIso.refl_trans _).trans
  apply (trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (ofEq_orderIso _)).trans
  apply (OrderIso.refl_trans _).trans
  exact (relabel_orderIso ..).trans ((symm_orderIso _).trans
    (congrArg OrderIso.symm (pullbackStratIso_orderIso ..)))

end pullbackProd

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
