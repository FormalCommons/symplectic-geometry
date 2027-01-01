/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Comap
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterMap
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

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
the closed stratum `Y_J^(e s')` of `σ`. The proof composes both sides of the equation on the left
with an isomorphism of their sources, made of the moves of the twists past `φ^*`, the square of `φ`
with the inclusions into the closed strata, and the identification of the pullbacks along the
inclusions of the two closed strata, which are the same set of `X_J^reg`. The two composites are
then the pullbacks along `φ` of the two sides of the field `o.normalIso_footprintMap` at `e s'`,
followed by the square of the footprint maps and `comapRegStratumIicOrientationSheafIso` at `I`.

For the left sides, this is the slice comparison of the closed strata under the change of poset,
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso`
(`CellLike/SliceOrientation/Comap.lean`). For the right sides, it is the restricted slice
comparison of the regular loci along the maps of the sets,
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq`
(`SliceNormalOrientation/InterMap.lean`), with the pullback of the swap of the twists along `φ`
(`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app`).

The proof follows that of `Orientation.normalIso_footprintMap_relabelNormalIso`
(`CellLike/Orientation/Relabel/Footprint.lean`) for the relabelled stratification. Since the atlas
does not change, the comparison of the orientation sheaves of the regular loci and the
identification of the normal factors drop out.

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
  set v := ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap
  have hN (K : Finset A) := o.comapNormalIso_hom e hdim hbdS K s'
  -- the square of `φ : W' ≃ₜ W` and the inclusions into the closed strata at `J`
  have sqi := σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_subtypeVal e hdim hbdS h s'
  -- the square of `φ` and the footprint maps into the closed strata at `I`
  have sqψ :=
    σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint e hdim hbdS h s'
  have eJ := σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS J s'
  have eI := σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I s'
  -- the restricted slice comparison of the regular loci along the maps of the closed strata
  have hIR := 𝒜.pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq
    k h ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')
    (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s')) _ _ v eJ eI sqi sqψ
  -- the field of `o` at `e s'`, pulled back along `φ` and followed by the comparison of the
  -- closed strata at `I`
  have key := congrArg (fun χ ↦ (Sheaf.pullback (ModuleCat.{u} k) v).map χ ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
      ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')))).map
      (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom)
    (o.normalIso_footprintMap h (e s'))
  simp only at key
  -- the slice comparison of the closed strata under the change of poset
  have hSR :=
   pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso
    σ e hdim hbdS k h s'
  refine (@cancel_epi _ _ _ _ _ ((Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) v).hom.app _ ≫
    (sheafCompose _ 𝕆[k, E](I, J)).map
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s')))) v).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line (e s'))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)))).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) eJ).hom.app
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))))) ?_ _ _).1 ?_
  · infer_instance
  refine Eq.trans ?_ (key.trans ?_)
  · -- the left sides: the slice comparison of the closed strata under the change of poset
    conv_rhs => rw [Functor.map_comp, Category.assoc, hSR]
    rw [Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
    simp only [Category.assoc]
    refine whisker_eq _ ?_
    simp only [← Functor.map_comp_assoc]
    refine eq_whisker (congrArg _ ?_) _
    -- what is left is an equation of sheaves on `W'`
    rw [hN]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    -- the identifications of the pullbacks along the inclusions of the closed strata cancel
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
    -- the pullback of `normalIso J (e s')` moved past the square of `φ`
    conv_rhs => rw [Functor.map_comp, Category.assoc,
      ← Sheaf.pullbackCompIsoOfComm_hom_app_assoc sqi,
      Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    simp only [Functor.map_comp, Category.assoc]
    -- the moves of the twist past the pullbacks around the square of `φ`
    rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app _ sqi]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
    exact Iso.hom_inv_id_app_assoc _ _ _
  · -- the right sides: the restricted slice comparison of the regular loci
    rw [hN I]
    conv_lhs => simp only [Functor.map_comp, Category.assoc]
    rw [Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    simp only [Category.assoc]
    rw [Functor.map_comp (sheafCompose _ 𝕆[k, E](I, J)), Category.assoc]
    have nat := (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line (e s')))
      (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
      (J := Opens.grothendieckTopology
        ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h))).hom.naturality
    simp only [Functor.comp_map] at nat
    rw [reassoc_of% nat]
    -- the restricted slice comparison for the change of poset, by that of `σ`
    have hIR' := (Iso.eq_inv_comp (Iso.app
      (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) v) _)).mpr hIR.symm
    rw [Iso.app_inv] at hIR'
    conv_rhs => rw [← Functor.map_comp_assoc, hIR']
    -- the identifications of the pullbacks along the inclusions of the closed strata at `I`
    -- cancel
    conv_rhs => simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Functor.map_comp, Category.assoc]
    -- the moves of the twist past the pullbacks around the square of the footprint maps
    rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app _ sqψ]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
    simp only [Functor.map_comp, Category.assoc]
    -- the swap of the twists pulled back along `φ`
    conv_rhs => rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app_assoc]
    simp only [v, Functor.map_comp, Category.assoc]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
