/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Comap
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterMap
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Footprint

/-!
# The isomorphisms of condition 3 under a change of poset are compatible with the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, `o`
orientation data of `σ` over `k`, `e : S' ≃o S` an order isomorphism, and `σ.comap e hdim hbdS`
the stratification of the same atlas by `S'` (`CellLike/Comap.lean`). This file proves
`normalIso_footprintMap_comapNormalIso`: for `I ⊆ J` and `s' : S'`, the isomorphisms
`o.comapNormalIso e hdim hbdS J s'` and `o.comapNormalIso e hdim hbdS I s'` satisfy the equation
of the field `normalIso_footprintMap` of orientation data of `σ.comap e hdim hbdS`, with the line
`o.line (e s')`.

Write `φ : W' ≃ₜ W` for `comapRegStratumIicSliceHomeomorph`, from the part `W'` of the slice of
`X_J^reg` over `X_I^reg` in the closed stratum of `s'` of the change of poset to its part `W` in
the closed stratum `Y_J^(e s')` of `σ`. The theorem is the case of
`Orientation.normalIso_footprintMap_of_homeomorph` (`CellLike/Orientation/Footprint.lean`) for
`φ`, the homeomorphisms `comapRegStratumIicHomeomorph` of the closed strata at `J` and `I`, the
identifications `TopCat.Sheaf.pullbackCompIsoOfEq` of the pullbacks along the inclusions of the two
closed strata, which are the same set of the regular locus, and the comparisons
`comapRegStratumIicOrientationSheafIso` of the closed strata. The change of poset keeps the atlas,
so the normal factors are the same and the morphism of normal factors is the identity.

The slice comparison of the closed strata that this needs is
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso`
(`CellLike/SliceOrientation/Comap.lean`). That of the regular loci is
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq`
(`SliceNormalOrientation/InterMap.lean`), for the maps of the closed strata.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set TopCat SymplecticGeometry
  TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {k : Type u} [CommRing k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

namespace Orientation

variable (o : σ.Orientation k) {I J : Finset A} (h : I ⊆ J) (s' : S')

/-- **The isomorphisms of condition 3 under a change of poset are compatible with the footprint
maps.** For `I ⊆ J` and `s' : S'`, the isomorphisms `o.comapNormalIso e hdim hbdS J s'` and
`o.comapNormalIso e hdim hbdS I s'` satisfy the equation of the field `normalIso_footprintMap` of
orientation data of `σ.comap e hdim hbdS`, with the line `o.line (e s')`. -/
theorem normalIso_footprintMap_comapNormalIso :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ 𝕆[k, E](I, J)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))
            (ofHom (ContinuousMap.subtypeVal
              ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)))).map
            (o.comapNormalIso e hdim hbdS J s').hom) ≫
      ((σ.comap e hdim hbdS).regStratumSliceNormalOrientationIso k h s').hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))).map
        (𝒜.regLocusSliceInterNormalOrientationIso k h
          ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))
          (ofHom (𝒜.regLocusSliceInterFootprint h
              ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')))).inv.app
        _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')))).map
        (o.comapNormalIso e hdim hbdS I s').hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  have eJ := σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS J s'
  have eI := σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I s'
  have sqi := σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_subtypeVal e hdim hbdS h s'
  -- the normal factors are the same on both sides, so the morphism `m` of the shared lemma is the
  -- identity, and its precomposition drops out of the two slice comparisons
  exact normalIso_footprintMap_of_homeomorph (σ.comap e hdim hbdS) o h (e s') h s'
    (σ.comapRegStratumIicHomeomorph e hdim hbdS J s')
    (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')
    (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s') sqi
    (σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint e hdim hbdS h s')
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eJ).symm.app
      (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eI).symm.app
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))
    (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS J k s')
    (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s')
    (o.comapNormalIso e hdim hbdS J s') (o.comapNormalIso e hdim hbdS I s')
    (o.comapNormalIso_hom e hdim hbdS J s') (o.comapNormalIso_hom e hdim hbdS I s') (𝟙 _)
    (by
      simpa only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] using
   pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso
          σ e hdim hbdS k h s')
    (by
      simpa only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp,
        Iso.app_inv, Iso.symm_inv] using
        𝒜.pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq k h
          ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s')) _ _ _ eJ eI sqi)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
