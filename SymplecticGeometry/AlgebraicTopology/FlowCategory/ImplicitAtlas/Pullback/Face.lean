/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.Pullback.Basic

/-!
# The face compatibility of the pullback of an implicit atlas

For an implicit atlas `𝒜` on a flow category diagram `D` and a map `f : Y ⟶ Z` of semisimplicial
sets, this file builds the isomorphism that the face compatibility `isoFace` of an implicit atlas
on `D.pullback f` asks for, from the atlases `pullbackAtlas` and stratifications `pullbackStrat`
of the pullback over each stratum [Pardon2016, Definition 7.2.4].

## Main definitions

* `FlowCategoryDiagram.ImplicitAtlas.pullbackIsoFace 𝒜 f h s`: for a face map `h` of the
  generators of `D.pullback f` and a stratum `s` of the pullback, the isomorphism that the field
  `isoFace` asks for, with its covering condition (`iUnion_footprint_pullback_faceInclusion`) and
  its order isomorphism (`pullbackIsoFace_orderIso`).
* `FlowCategoryDiagram.ImplicitAtlas.relabelPullbackStratIso`: for an embedding `g` into the index
  set of the pullback over `s`, the transported stratification of `𝒜` relabelled along `g`
  followed by `FlowModule.strataPullbackAtlasIndexEquiv` is isomorphic to `pullbackStrat`
  relabelled along `g`.

## Implementation notes

`pullbackIsoFace` is `𝒜.isoFace (h.map f)`, relabelled along
`FlowModule.strataPullbackAtlasIndexEquiv` and transported along `pullbackHomeomorph`, composed
with `pullbackStratIso` on the side of `s` and `relabelPullbackStratIso` on the side of
`s.face h`. On that side the stratum of `D` below is the image `(s.face h).map f`, while
`isoFace` of `𝒜` ends at the face `(s.map f).face (h.map f)`; the two are equal
(`FlowModule.strataPullbackOrderIso_face`) but not by definition, so their index sets are
different types, and `stratCongrIso` and `iUnion_footprint_congr` carry the atlas and the covering
condition from one to the other, the embeddings of index sets agreeing by
`FlowModule.strataPullbackAtlasIndexEquiv_faceInclusion`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Set TauCeti TauCeti.ImplicitAtlasWithBoundary

universe w

namespace SymplecticGeometry

namespace FlowCategoryDiagram

namespace ImplicitAtlas

variable {Z : SemiSSet.{w}}

/-! ### The target side: relabelling `pullbackStrat` -/

section pullback

open FlowModule (strataPullbackAtlasIndexEquiv)

variable {Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t : Triple (D.pullback f).P}
  (s : (D.pullback f).strata t)

open Classical in
/-- If the footprints of the pullback atlas at the images of an embedding `g` cover, then so do
the footprints of the atlas of `𝒜` over the image of `s`, transported along the inverse of
`pullbackHomeomorph s`, at the images of `g` followed by `strataPullbackAtlasIndexEquiv`. -/
theorem iUnion_footprint_transport_map_of_pullbackAtlas {A : Type*}
    (g : A ↪ Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)
    (hg' : ⋃ I : Finset A, (𝒜.pullbackAtlas f s).footprint (I.map g) = univ) :
    ⋃ I : Finset A, ((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).transport
      (pullbackHomeomorph s).symm
      (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)).footprint
        (I.map (g.trans (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding)) = univ := by
  convert hg' using 1
  simp [pullbackAtlas_def, footprint_relabel, Finset.map_map,
    ImplicitAtlas.Core.footprint_transport]

open Classical CellLikeStratification in
/-- For an embedding `g` into the index set of the pullback over `s`, the cell-like stratified
atlas of `𝒜` over the image of `s`, transported along the inverse of `pullbackHomeomorph s` and
relabelled along `g` followed by `strataPullbackAtlasIndexEquiv`, is isomorphic to `pullbackStrat`
over `s` relabelled along `g`: this is `pullbackStratIso`, read backwards, after the relabelling
along `g`. -/
noncomputable def relabelPullbackStratIso {A : Type*} [DecidableEq A]
    (g : A ↪ Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)
    (hg' : ⋃ I : Finset A, (𝒜.pullbackAtlas f s).footprint (I.map g) = univ) :
    (((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).transport
        (pullbackHomeomorph s).symm
        (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)).relabel
        (g.trans (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding)
        (𝒜.iUnion_footprint_transport_map_of_pullbackAtlas f s g hg')).Iso
      ((𝒜.pullbackStrat f s).relabel g hg') :=
  (relabelRelabelIso ((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).transport
      (pullbackHomeomorph s).symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s))
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding g
    (ImplicitAtlasWithBoundary.iUnion_footprint_transport_map _ _
      (𝒜.iUnion_footprint_pullback f s) _ _)
    (by simpa only [footprint_relabel, Finset.map_map] using
      𝒜.iUnion_footprint_transport_map_of_pullbackAtlas f s g hg')).symm.trans <|
  (((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).transportRelabelIso
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding (𝒜.iUnion_footprint_pullback f s)
    (pullbackHomeomorph s).symm
    (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s)).symm.relabel _ _).trans <|
  ((𝒜.pullbackStratIso f s).symm.relabel _ _)

open Classical CellLikeStratification in
/-- The order isomorphism of `relabelPullbackStratIso` is the inverse of
`FlowModule.iicPullbackOrderIso s`. -/
@[simp]
theorem relabelPullbackStratIso_orderIso {A : Type*} [DecidableEq A]
    (g : A ↪ Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)
    (hg' : ⋃ I : Finset A, (𝒜.pullbackAtlas f s).footprint (I.map g) = univ) :
    (𝒜.relabelPullbackStratIso f s g hg').orderIso =
      (FlowModule.iicPullbackOrderIso s).symm := by
  dsimp only [relabelPullbackStratIso]
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.symm_orderIso _).trans
    (congrArg OrderIso.symm (relabelRelabelIso_orderIso ..)))).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.relabel_orderIso ..).trans
    ((Iso.symm_orderIso _).trans (congrArg OrderIso.symm (transportRelabelIso_orderIso ..))))).trans
  apply (OrderIso.refl_trans _).trans
  exact (Iso.relabel_orderIso ..).trans
    ((Iso.symm_orderIso _).trans (congrArg OrderIso.symm (𝒜.pullbackStratIso_orderIso f _)))

end pullback

/-! ### The compatibility of the pullback with face maps -/

section pullbackFace

open FlowModule (strataPullbackAtlasIndexEquiv atlasDim_strataPullbackOrderIso
  atlasDim_iicPullbackOrderIso)

variable {Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t t' : Triple (D.pullback f).P} {n : ℕ}
  (h : t.IsFace n t') (s : (D.pullback f).strata t')

open Classical in
/-- The regular footprints of the atlas of `𝒜` over the face along `h.map f` of the image of `s`
cover its base at the finite sets of indices of the pullback over `s`, through
`strataPullbackAtlasIndexEquiv` and the inclusion of index sets along `h.map f`. -/
lemma iUnion_footprint_faceInclusion_strataPullbackAtlasIndexEquiv :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val),
      (𝒜.atlas (t.map f) ⟨(D.X.strataPullbackOrderIso f _ t' s).val.face (h.map f),
        FlowModule.face_mem_strata (h.map f) (D.X.strataPullbackOrderIso f _ t' s).prop⟩).footprint
        (I.map ((strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding.trans
          (Stratum.atlasIndex.faceInclusion 𝒜.Abar (h.map f) _))) = univ := by
  have H := 𝒜.iUnion_footprint_faceInclusion (h.map f) (D.X.strataPullbackOrderIso f _ t' s)
  rw [← (strataPullbackAtlasIndexEquiv s 𝒜.Abar).finsetCongr.surjective.iUnion_comp] at H
  simpa only [Equiv.finsetCongr_apply, Finset.map_map] using H

open Classical in
/-- For a face map `h` of the pullback and a stratum `s` of its face, the regular footprints of
the atlas of the pullback over `s.face h`, at the finite sets of indices over `s`, cover its base:
through `strataPullbackAtlasIndexEquiv` they are those of `𝒜` along the face map `h.map f`
(`iUnion_footprint_faceInclusion`). -/
lemma iUnion_footprint_pullback_faceInclusion :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val),
      (𝒜.pullbackAtlas f ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).footprint
        (I.map (Stratum.atlasIndex.faceInclusion _ h s.val)) = univ := by
  refine ImplicitAtlasWithBoundary.iUnion_footprint_transport_map _ _ ?_ _ _
  simp only [footprint_castDim, footprint_relabel, Finset.map_map]
  exact 𝒜.iUnion_footprint_congr (FlowModule.strataPullbackOrderIso_face h s).symm
    (FlowModule.strataPullbackAtlasIndexEquiv_faceInclusion 𝒜.Abar h s)
    (𝒜.iUnion_footprint_faceInclusion_strataPullbackAtlasIndexEquiv f h s)

open Classical CellLikeStratification in
/-- **The second compatibility of the pullback**, for a face map `h` of the pullback and a stratum
`s` of its face: the cell-like stratified atlas of the pullback over `s`, transported along the
face homeomorphism, is isomorphic to that over `s.face h` relabelled along
`Stratum.atlasIndex.faceInclusion`. It is the isomorphism `isoFace` of `𝒜` along `h.map f`,
relabelled along `strataPullbackAtlasIndexEquiv` and transported along `pullbackHomeomorph`, with
the changes of poset and of dimension of `pullbackStrat` taken off on one side and put back on the
other (`comapIso`, `castDimIso`); the two strata of `D` below, `(s.face h).map f` and
`(s.map f).face (h.map f)`, are equal only propositionally, and `stratCongrIso` compares their
atlases. -/
noncomputable def pullbackIsoFace :
    ((𝒜.pullbackStrat f s).transport ((D.pullback f).faceHomeomorph h s)
        ((D.pullback f).boundary_eq_preimage_faceHomeomorph h s)).Iso
      ((𝒜.pullbackStrat f ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩).relabel
        (Stratum.atlasIndex.faceInclusion _ h s.val)
        (𝒜.iUnion_footprint_pullback_faceInclusion f h s)) :=
  let s' := D.X.strataPullbackOrderIso f _ t' s
  let sf : (D.pullback f).strata t := ⟨s.val.face h, FlowModule.face_mem_strata h s.prop⟩
  let u := D.X.strataPullbackOrderIso f _ t sf
  let u' : D.strata (t.map f) :=
    ⟨s'.val.face (h.map f), FlowModule.face_mem_strata (h.map f) s'.prop⟩
  let hu := (FlowModule.strataPullbackOrderIso_face h s).symm
  have hbf := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm sf
  let g' := (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding.trans
    (Stratum.atlasIndex.faceInclusion 𝒜.Abar (h.map f) s'.val)
  let g := (Stratum.atlasIndex.faceInclusion _ h s.val).trans
    (strataPullbackAtlasIndexEquiv sf 𝒜.Abar).toEmbedding
  have hg' := 𝒜.iUnion_footprint_faceInclusion_strataPullbackAtlasIndexEquiv f h s
  have hgg := FlowModule.strataPullbackAtlasIndexEquiv_faceInclusion 𝒜.Abar h s
  have hg := 𝒜.iUnion_footprint_congr hu hgg hg'
  have hg'' := ImplicitAtlasWithBoundary.iUnion_footprint_transport_map (f := g') (hf := hg')
    (e := Homeomorph.setCongr (congrArg (D.stratum _ ⁻¹' Iic ·) hu))
    (hbd := closedStratumBoundary_eq_preimage_setCongr hu)
  let e₂ := (Homeomorph.setCongr (congrArg (D.stratum _ ⁻¹' Iic ·) hu)).trans
    (pullbackHomeomorph sf).symm
  have hb₂ : closedStratumBoundary (⟨s'.val.face (h.map f), FlowModule.face_mem_strata (h.map f)
      s'.prop⟩ : D.strata (t.map f)) = e₂ ⁻¹' closedStratumBoundary sf :=
    (closedStratumBoundary_eq_preimage_setCongr hu).trans
      (congrArg _ (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm sf))
  -- the source side: take off the changes of poset and of dimension of `pullbackStrat f s`
  ((𝒜.pullbackStratIso f s).transport ((D.pullback f).faceHomeomorph h s)
    ((D.pullback f).boundary_eq_preimage_faceHomeomorph h s)
    ((D.pullback f).boundary_eq_preimage_faceHomeomorph h s)).trans <|
  -- write the transport as one along the face homeomorphism of `D` followed by `e₂`, then
  -- commute it with the relabelling along `strataPullbackAtlasIndexEquiv s`
  (Iso.transportCongr ((𝒜.strat (t'.map f) s').relabel
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding (𝒜.iUnion_footprint_pullback f s))
    ((pullbackHomeomorph s).symm.trans ((D.pullback f).faceHomeomorph h s))
    ((closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s).trans
      (congrArg _ ((D.pullback f).boundary_eq_preimage_faceHomeomorph h s)))
    (pullbackHomeomorph_symm_trans_faceHomeomorph h s)
    ((D.boundary_eq_preimage_faceHomeomorph (h.map f) s').trans (congrArg _ hb₂))).trans <|
  ((𝒜.strat (t'.map f) s').transportRelabelIso
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding (𝒜.iUnion_footprint_pullback f s)
    ((D.faceHomeomorph (h.map f) s').trans e₂)
    ((D.boundary_eq_preimage_faceHomeomorph (h.map f) s').trans (congrArg _ hb₂))).trans <|
  -- the `isoFace` of `𝒜` along `h.map f` at `s'`, transported along `e₂` and relabelled
  (((𝒜.isoFace (h.map f) s').transport e₂ hb₂ hb₂).relabel
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding _).trans <|
  -- commute the relabelling along the face inclusion with the transport, and merge it with the
  -- relabelling along `strataPullbackAtlasIndexEquiv s` into one along `g'`
  (((𝒜.strat (t.map f) u').transportRelabelIso (Stratum.atlasIndex.faceInclusion 𝒜.Abar
    (h.map f) s'.val) (𝒜.iUnion_footprint_faceInclusion (h.map f) s') e₂ hb₂).relabel
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding _).trans <|
  (relabelRelabelIso ((𝒜.strat (t.map f) u').transport e₂ hb₂)
    (Stratum.atlasIndex.faceInclusion 𝒜.Abar (h.map f) s'.val)
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding _ _).trans <|
  -- the change of stratum: from `u'` to the equal stratum `u`, through `stratCongrIso`
  (((𝒜.strat (t.map f) u').transport
    (Homeomorph.setCongr (congrArg (D.stratum _ ⁻¹' Iic ·) hu))
    (closedStratumBoundary_eq_preimage_setCongr hu)).transportRelabelIso g' hg''
    (pullbackHomeomorph sf).symm hbf).symm.trans <|
  ((((𝒜.strat (t.map f) u').transportRelabelIso g' hg'
    (Homeomorph.setCongr (congrArg (D.stratum _ ⁻¹' Iic ·) hu))
    (closedStratumBoundary_eq_preimage_setCongr hu)).symm.trans
    (𝒜.stratCongrIso hu hgg hg')).transport (pullbackHomeomorph sf).symm hbf hbf).trans <|
  ((𝒜.strat (t.map f) u).transportRelabelIso g hg (pullbackHomeomorph sf).symm hbf).trans <|
  -- the target side: put back the changes of poset and of dimension of `pullbackStrat f sf`
  𝒜.relabelPullbackStratIso f sf (Stratum.atlasIndex.faceInclusion _ h s.val)
    (𝒜.iUnion_footprint_pullback_faceInclusion f h s)

open Classical CellLikeStratification in
/-- The order isomorphism of `pullbackIsoFace` is that of `isoFace` of `𝒜` along `h.map f`, read
through `FlowModule.iicPullbackOrderIso` on both sides and the identification of the posets of
the strata below the two equal strata `(s.map f).face (h.map f)` and `(s.face h).map f` of `D`. -/
theorem pullbackIsoFace_orderIso :
    (𝒜.pullbackIsoFace f h s).orderIso =
      (FlowModule.iicPullbackOrderIso s).trans ((𝒜.isoFace (h.map f) _).orderIso.trans
        ((Set.orderIsoOfEq _ _
          (congrArg Iic (FlowModule.strataPullbackOrderIso_face h s).symm)).trans
          (FlowModule.iicPullbackOrderIso _).symm)) := by
  dsimp only [pullbackIsoFace]
  -- the pieces of the composite, in order; all but three have the identity as order isomorphism
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.transport_orderIso ..).trans
    (𝒜.pullbackStratIso_orderIso f s))).trans
  apply congrArg (OrderIso.trans _ ·)
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (Iso.transportCongr_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  refine congrArg₂ OrderIso.trans ((Iso.relabel_orderIso ..).trans (Iso.transport_orderIso ..)) ?_
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _)
    ((Iso.relabel_orderIso ..).trans (transportRelabelIso_orderIso ..))).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (relabelRelabelIso_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.symm_orderIso _).trans
    (congrArg OrderIso.symm (transportRelabelIso_orderIso ..)))).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.transport_orderIso ..).trans
    ((Iso.trans_orderIso _ _).trans ((congrArg (OrderIso.trans · _) ((Iso.symm_orderIso _).trans
      (congrArg OrderIso.symm (transportRelabelIso_orderIso ..)))).trans
      ((OrderIso.refl_trans _).trans (stratCongrIso_orderIso ..)))))).trans
  apply congrArg (OrderIso.trans _ ·)
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  exact 𝒜.relabelPullbackStratIso_orderIso f _ _ _

end pullbackFace

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
