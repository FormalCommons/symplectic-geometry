/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.Pullback
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Relabel

/-!
# The first compatibility of the pullback of an implicit atlas

For a map `f : Y ⟶ Z` and an implicit atlas `𝒜` on a flow category diagram `D` over `Z`, this
file builds the isomorphism that the compatibility `isoLE` of an implicit atlas on `D.pullback f`
[Pardon2016, Definition 7.2.4] asks for, from the atlases `pullbackAtlas` and stratifications
`pullbackStrat` of `FlowCategory/ImplicitAtlas/Pullback.lean`.

## Main definitions and results

* `FlowModule.strataPullbackAtlasIndexEquiv_inclusion`: for strata `s ≤ s'` of a pullback,
  `strataPullbackAtlasIndexEquiv` commutes with the inclusions of index sets
  (`Stratum.atlasIndex.mapEquiv_inclusion`).
* `FlowCategoryDiagram.ImplicitAtlas.pullbackCastDimComapIso 𝒜 f s`: over a stratum `s` of
  `D.pullback f`, the isomorphism that undoes the change of poset and of dimension of
  `pullbackStrat`, with order isomorphism `FlowModule.iicPullbackOrderIso s`
  (`pullbackCastDimComapIso_orderIso`).
* `FlowCategoryDiagram.ImplicitAtlas.iUnion_footprint_relabel_pullback_inclusion` and
  `FlowCategoryDiagram.ImplicitAtlas.iUnion_footprint_pullbackAtlas_inclusion`: for strata
  `s ≤ s'` of `D.pullback f`, the regular footprints over `s` at the finite sets of indices over
  `s'` cover, for the relabelled atlas of `𝒜` over the image of `s` and for `pullbackAtlas f s`.
* `FlowCategoryDiagram.ImplicitAtlas.pullbackIsoLE 𝒜 f h`: the first compatibility of the
  pullback, for strata `s ≤ s'` of `D.pullback f`, built from `isoLE` of `𝒜` for the images of
  `s ≤ s'`. Its order isomorphism is that of `isoLE` of `𝒜`, read through
  `FlowModule.iicPullbackOrderIso` (`iicPullbackOrderIso_pullbackIsoLE_orderIso_apply`).

## Implementation notes

The isomorphism `pullbackCastDimComapIso` at the larger stratum is restricted to the closed
stratum of the smaller one with `Iso.restrictOfEq`, since its order isomorphism sends that stratum
to the image of the smaller one only up to a propositional equality. Relabelling commutes with
transport by `CellLikeStratification.transportRelabelIso`, which enters three times. The proof of
the order isomorphism goes through each isomorphism of the composite with `apply`, as that of
`isoLE_restrict_orderIso` does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Set TauCeti TauCeti.ImplicitAtlasWithBoundary

universe u v w

namespace SymplecticGeometry

namespace FlowModule

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] {f : Y ⟶ Z} {W : FlowModule P C} {empty : C → Prop}
  {t : Triple (P.pullback f)}

variable (Abar : Triple P → Type*) in
/-- For strata `s ≤ s'` of the pullback, `strataPullbackAtlasIndexEquiv` carries the inclusion of
index sets along `s ≤ s'` to that along their images (`Stratum.atlasIndex.mapEquiv_inclusion`). -/
lemma strataPullbackAtlasIndexEquiv_inclusion {s s' : (W.pullback f).strata empty t} (h : s ≤ s')
    (x : Stratum.atlasIndex (fun u ↦ Abar (u.map f)) s'.val) :
    strataPullbackAtlasIndexEquiv s Abar (Stratum.atlasIndex.inclusion _ h x) =
      Stratum.atlasIndex.inclusion Abar ((W.strataPullbackOrderIso f empty t).monotone h)
        (strataPullbackAtlasIndexEquiv s' Abar x) := by
  rw [strataPullbackAtlasIndexEquiv_def, strataPullbackAtlasIndexEquiv_def]
  exact Stratum.atlasIndex.mapEquiv_inclusion h x

end FlowModule

namespace FlowCategoryDiagram

namespace ImplicitAtlas

open FlowModule (strataPullbackAtlasIndexEquiv atlasDim_strataPullbackOrderIso
  atlasDim_iicPullbackOrderIso)

variable {Z Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z) {t : Triple (D.pullback f).P}

open Classical CellLikeStratification in
/-- Over a stratum `s` of `D.pullback f`, the stratification that `pullbackStrat f s` transports is
isomorphic to the cell-like stratification of `𝒜` over the image of `s`, relabelled along
`strataPullbackAtlasIndexEquiv`: the change of dimension and the change of poset are undone
(`castDimIso`, `comapIso`). Transported along `pullbackHomeomorph s`, it is `pullbackStratIso`. -/
noncomputable def pullbackCastDimComapIso (s : (D.pullback f).strata t) :
    ((((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
      (𝒜.iUnion_footprint_pullback f s)).comap (FlowModule.iicPullbackOrderIso s)
      (atlasDim_iicPullbackOrderIso s) (OrderIso.preimage_lowerSetIio_top _)).castDim
      (atlasDim_strataPullbackOrderIso s)).Iso
      ((𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
        (𝒜.iUnion_footprint_pullback f s)) :=
  (castDimIso _ _).trans (comapIso _ _ _ _)

open Classical CellLikeStratification Iso in
/-- The order isomorphism of `pullbackCastDimComapIso f s` is `FlowModule.iicPullbackOrderIso s`. -/
@[simp]
theorem pullbackCastDimComapIso_orderIso (s : (D.pullback f).strata t) :
    (𝒜.pullbackCastDimComapIso f s).orderIso = FlowModule.iicPullbackOrderIso s := by
  rw [pullbackCastDimComapIso, trans_orderIso, castDimIso_orderIso, comapIso_orderIso,
    OrderIso.refl_trans]

open Classical in
/-- For strata `s ≤ s'` of `D.pullback f`, the regular footprints of the relabelled atlas of `𝒜`
over the image of `s` cover its base at the finite sets of indices of the pullback over `s'`:
through `FlowModule.strataPullbackAtlasIndexEquiv_inclusion`, these are the finite sets of indices
of `𝒜` over the image of `s'`, whose footprints cover by `iUnion_footprint_inclusion`. -/
theorem iUnion_footprint_relabel_pullback_inclusion {s s' : (D.pullback f).strata t}
    (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s'.val),
      ((𝒜.atlas (t.map f) (D.X.strataPullbackOrderIso f _ t s)).relabel _
          (𝒜.iUnion_footprint_pullback f s)).footprint
        (I.map (Stratum.atlasIndex.inclusion _ h)) = univ := by
  simp only [footprint_relabel, Finset.map_map]
  refine (𝒜.atlas _ _).iUnion_footprint_map_eq_univ_of_range_subset ?_
    (𝒜.iUnion_footprint_inclusion ((D.X.strataPullbackOrderIso f _ t).monotone h))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (strataPullbackAtlasIndexEquiv s' 𝒜.Abar).surjective x
  exact ⟨y, FlowModule.strataPullbackAtlasIndexEquiv_inclusion _ h y⟩

open Classical in
/-- For strata `s ≤ s'` of `D.pullback f`, the regular footprints of the atlas of the pullback
over `s`, at the finite sets of indices over `s'`, cover the closed stratum of `s`. -/
theorem iUnion_footprint_pullbackAtlas_inclusion {s s' : (D.pullback f).strata t} (h : s ≤ s') :
    ⋃ I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s'.val),
      (𝒜.pullbackAtlas f s).footprint (I.map (Stratum.atlasIndex.inclusion _ h)) = univ :=
  iUnion_footprint_transport_map _ _
    (by simpa only [footprint_castDim] using 𝒜.iUnion_footprint_relabel_pullback_inclusion f h) _ _

open Classical CellLikeStratification in
/-- The **first compatibility of the pullback**: for strata `s ≤ s'` of `D.pullback f`, the
restriction of `pullbackStrat f s'` to the closed stratum of `s`, transported along
`restrictHomeomorph`, is isomorphic to `pullbackStrat f s` relabelled along the inclusion of index
sets. With `r ≤ r'` the images of `s ≤ s'` (`FlowModule.strataPullbackOrderIso`), it is the
compatibility `isoLE` of `𝒜` for `r ≤ r'`, relabelled along `strataPullbackAtlasIndexEquiv` and
transported along `pullbackHomeomorph s`, composed on the left with the isomorphisms that move the
restriction inside the transport (`restrictCellLikeStratificationTransportIso`), undo the change
of dimension and of poset (`Iso.restrictOfEq` of `castDimIso` and `comapIso`) and move the
relabelling out of the restriction (`restrictCellLikeStratificationRelabelIso`), and on the right
with the identification of the two composite relabellings (`relabelRelabelCongrIso`, along
`FlowModule.strataPullbackAtlasIndexEquiv_inclusion`) and the inverses of `castDimIso` and
`comapIso`. -/
noncomputable def pullbackIsoLE {s s' : (D.pullback f).strata t} (h : s ≤ s') :
    (((𝒜.pullbackStrat f s').restrictCellLikeStratification ⟨s, h⟩).transport
        (restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h)
        (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h)).Iso
      ((𝒜.pullbackStrat f s).relabel (Stratum.atlasIndex.inclusion _ h)
        (𝒜.iUnion_footprint_pullbackAtlas_inclusion f h)) := by
  have hr := (D.X.strataPullbackOrderIso f _ t).monotone h
  -- instance search does not find this one under the transports below
  have : Finite (Iic s') := inferInstance
  let σ' := 𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s')
  let ι' := (strataPullbackAtlasIndexEquiv s' 𝒜.Abar).toEmbedding
  let hs' := 𝒜.iUnion_footprint_pullback f s'
  let σ₀' := ((σ'.relabel ι' hs').comap (FlowModule.iicPullbackOrderIso s')
    (atlasDim_iicPullbackOrderIso s') (OrderIso.preimage_lowerSetIio_top _)).castDim
    (atlasDim_strataPullbackOrderIso s')
  let Φ := 𝒜.pullbackCastDimComapIso f s'
  let σ := 𝒜.strat (t.map f) (D.X.strataPullbackOrderIso f _ t s)
  let p := (pullbackHomeomorph s).symm
  have hp := closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s
  let e' := restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h
  have hbd' := boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_pullbackStrat f s') h
  let e := restrictHomeomorph (𝒜.baseStratum_strat (t.map f) _) hr
  have hbd := (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat (t.map f) _) hr).trans
    (congrArg (e ⁻¹' ·) hp)
  have hbdr := (σ'.preimage_restrictAtlas_relabel_boundary ι' hs'
    ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩).trans (congrArg (_ ⁻¹' ·) hbd)
  have hcov := 𝒜.iUnion_footprint_relabel_pullback_inclusion f h
  have ht : Φ.orderIso (⟨s, h⟩ : Iic s') = ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩ := by
    rw [pullbackCastDimComapIso_orderIso]
    exact Subtype.ext (Subtype.ext (FlowModule.coe_coe_iicPullbackOrderIso_apply ..))
  -- the closed stratum of the image of `s` in the relabelled stratification over the image of
  -- `s'`, identified with that of `s` in the pullback; it keeps each point
  let g := (Homeomorph.setCongr (σ'.preimage_baseStratum_relabel_Iic ι' hs'
    ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩)).trans
    (e.trans p)
  let e₀ := ((pullbackHomeomorph s').symm.sets (σ₀'.preimage_baseStratum_transport_Iic
    (pullbackHomeomorph s').symm (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s')
    ⟨s, h⟩)).trans e'
  -- every homeomorphism on either side keeps each point
  have he : e₀ = (Homeomorph.setCongr (Φ.preimage_baseStratum_Iic_of_eq ht)).trans g := by
    refine Homeomorph.ext fun x ↦ Subtype.ext ?_
    refine (coe_restrictHomeomorph_apply (𝒜.baseStratum_pullbackStrat f s') h _).trans ?_
    refine Eq.trans ?_ (coe_pullbackHomeomorph_symm_apply s _).symm
    refine Eq.trans ?_ (coe_restrictHomeomorph_apply (𝒜.baseStratum_strat (t.map f) _) hr _).symm
    simp [Homeomorph.setCongr_apply]
  exact ((σ₀'.restrictCellLikeStratificationTransportIso (pullbackHomeomorph s').symm
      (closedStratumBoundary_eq_preimage_pullbackHomeomorph_symm s') ⟨s, h⟩).transport
      e' hbd' hbd').trans <|
    (Iso.transportCongr (σ₀'.restrictCellLikeStratification (⟨s, h⟩ : Iic s')) e₀
      ((σ₀'.preimage_restrictAtlas_transport_boundary _ _ _).trans (congrArg (_ ⁻¹' ·) hbd')) he
      ((Φ.preimage_restrictAtlas_boundary_of_eq ht).trans (congrArg (_ ⁻¹' ·) hbdr))).trans <|
    ((Φ.restrictOfEq ht).transport g hbdr hbdr).trans <|
    ((σ'.restrictCellLikeStratificationRelabelIso ι' hs'
      ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩).transport (e.trans p) hbd hbd).trans <|
    (CellLikeStratification.transportRelabelIso
      (σ'.restrictCellLikeStratification ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩) ι'
      (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) (e.trans p) hbd).trans <|
    (CellLikeStratification.transportRelabelIso
      ((σ'.restrictCellLikeStratification ⟨D.X.strataPullbackOrderIso f _ t s, hr⟩).transport e
        (boundary_eq_preimage_restrictHomeomorph (𝒜.baseStratum_strat _ _) hr)) ι'
      ((σ'.restrictAtlas _).iUnion_footprint_transport_map ι'
        (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) _ _) p hp).symm.trans <|
    (((𝒜.isoLE hr).relabel ι' ((σ'.restrictAtlas _).iUnion_footprint_transport_map ι'
      (σ'.iUnion_footprint_restrictAtlas_map ι' hs' _) _ _)).transport p hp hp).trans <|
    ((σ.relabelRelabelCongrIso (g := ι') (g' := Stratum.atlasIndex.inclusion _ h)
      (𝒜.iUnion_footprint_inclusion hr)
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ (Equiv.surjective _))
      (𝒜.iUnion_footprint_pullback f s) hcov
      (Function.Embedding.ext fun y ↦
        (FlowModule.strataPullbackAtlasIndexEquiv_inclusion _ h y).symm)).transport
      p hp hp).trans <|
    (((𝒜.pullbackCastDimComapIso f s).symm.relabel (Stratum.atlasIndex.inclusion _ h)
      hcov).transport p hp hp).trans
      (CellLikeStratification.transportRelabelIso _ _ _ _ _)

open Classical CellLikeStratification CellLikeStratification.Iso in
/-- The order isomorphism of `pullbackIsoLE`: for strata `s ≤ s'` of `D.pullback f` and a stratum
`x` below `⟨s, h⟩` among the strata below `s'`, the image of `x` under the order isomorphism of
`pullbackIsoLE f h`, sent along `FlowModule.iicPullbackOrderIso s` to a stratum of `D`, is the
image under the order isomorphism of `𝒜.isoLE` (for the images of `s ≤ s'`) of the image of `x`
along `FlowModule.iicPullbackOrderIso s'`. -/
theorem iicPullbackOrderIso_pullbackIsoLE_orderIso_apply {s s' : (D.pullback f).strata t}
    (h : s ≤ s') (x : Iic (⟨s, h⟩ : Iic s')) :
    FlowModule.iicPullbackOrderIso s ((𝒜.pullbackIsoLE f h).orderIso x) =
      (𝒜.isoLE ((D.X.strataPullbackOrderIso f _ t).monotone h)).orderIso
        ⟨FlowModule.iicPullbackOrderIso s' x.val,
          ((FlowModule.iicPullbackOrderIso s').monotone x.property).trans_eq
            (Subtype.ext (Subtype.ext (FlowModule.coe_coe_iicPullbackOrderIso_apply ..)))⟩ := by
  unfold pullbackIsoLE
  extract_lets hr _ σ' ι' hs' σ₀' Φ σ p hp e' hbd' e hbd hbdr hcov ht g e₀
  refine (congrArg (fun φ ↦ FlowModule.iicPullbackOrderIso s (φ x)) (?_ :
    _ = (Φ.restrictOfEq ht).orderIso.trans ((𝒜.isoLE hr).orderIso.trans
      (𝒜.pullbackCastDimComapIso f s).orderIso.symm))).trans ?_
  · apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (restrictCellLikeStratificationTransportIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transportCongr_orderIso ..)).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transport_orderIso ..)).trans
    refine congrArg (OrderIso.trans _) ?_
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (restrictCellLikeStratificationRelabelIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((symm_orderIso _).trans
      ((congrArg OrderIso.symm (transportRelabelIso_orderIso ..)).trans
        (OrderIso.symm_refl _)))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (relabel_orderIso ..))).trans
    refine congrArg (OrderIso.trans _) ?_
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) ((transport_orderIso ..).trans
      (relabelRelabelCongrIso_orderIso ..))).trans
    apply (OrderIso.refl_trans _).trans
    apply (trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans _ ·) (transportRelabelIso_orderIso ..)).trans
    apply (OrderIso.trans_refl _).trans
    exact (transport_orderIso ..).trans ((relabel_orderIso ..).trans (symm_orderIso _))
  · rw [OrderIso.trans_apply, OrderIso.trans_apply, pullbackCastDimComapIso_orderIso,
      OrderIso.apply_symm_apply]
    congr 1
    exact Subtype.ext ((Φ.coe_restrictOfEq_orderIso_apply ht x).trans
      (by rw [pullbackCastDimComapIso_orderIso]))

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
