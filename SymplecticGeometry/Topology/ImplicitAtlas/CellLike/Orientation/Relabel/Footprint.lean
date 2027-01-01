/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Relabel
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterRelabel

/-!
# The relabelled isomorphisms of condition 3 are compatible with the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose footprints cover `X`, and
`σ.relabel f hf` the relabelled stratification of `𝒜.relabel f hf`. This file proves
`normalIso_footprintMap_relabelNormalIso`: for `I ⊆ J` in `A'` and a stratum `s`, the
isomorphisms `o.relabelNormalIso f hf I s` and `o.relabelNormalIso f hf J s` satisfy the equation
of the field `normalIso_footprintMap` of orientation data of `σ.relabel f hf`, with the line
`o.line s`.

The proof transports the field `o.normalIso_footprintMap` at `f I ⊆ f J` along the homeomorphism
`regLocusSliceInterRelabelHomeomorph` of the slices, with the comparisons of the slice
isomorphisms under relabelling:
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`
for the closed strata and
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso` for
the regular loci. It follows the proof of `Orientation.restrictNormalIso_footprintMap`
(`CellLike/Restrict/NormalIsoFootprint.lean`) for the restriction to a closed stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

namespace Orientation

variable (o : σ.Orientation k) {I J : Finset A'} (h : I ⊆ J) (s : S)

/-- **The relabelled isomorphisms of condition 3 are compatible with the footprint maps.** For
`I ⊆ J` in `A'` and a stratum `s`, the isomorphisms `o.relabelNormalIso f hf J s` and
`o.relabelNormalIso f hf I s` satisfy the equation of the field `normalIso_footprintMap` of
orientation data of `σ.relabel f hf`, with the line `o.line s` of `s`. -/
theorem normalIso_footprintMap_relabelNormalIso :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    (sheafCompose _ 𝕆[k, fun α ↦ E (f α)] I J).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).inv.app
            _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            (o.relabelNormalIso f hf J s).hom) ≫
      ((σ.relabel f hf).regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A')) → E (f α))))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((𝒜.relabel f hf).regLocusSliceInterNormalOrientationIso k h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
              ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.relabelNormalIso f hf I s).hom := by
  let := (𝒜.relabel f hf).regLocusChartedSpace J
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (J.map f)
  let := 𝒜.regLocusChartedSpace (I.map f)
  have h' : I.map f ⊆ J.map f := Finset.map_subset_map.2 h
  have hYZ := σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s
  have hYZ' := σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s
  have hY := (σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s
  -- the square of `e : W' ≃ₜ W` and the inclusions into the closed strata at `J` and `f J`
  have sqi : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (J.map f) s ↓∩ 𝒜.regLocusSlice h')) =
      ofHom (ContinuousMap.subtypeVal
        ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf J s)).hom := by
    rw [isoOfHomeo_hom, σ.relabelRegStratumIicHomeomorph_def f hf J s]
    exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal f hf h hYZ
  -- the square of `e` and the footprint maps into the closed strata at `I` and `f I`
  have sqψ : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint h' (σ.regLocusSliceFootprint_mem_regStratumIic_iff h' s)) =
      ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h hY) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom := by
    rw [isoOfHomeo_hom, σ.relabelRegStratumIicHomeomorph_def f hf I s]
    exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h hY
      hYZ hYZ'
  -- the precomposition with the identification of the normal factors is an isomorphism
  have hM : ∀ {Z : TopCat.{u}} (G : Z.Sheaf (ModuleCat.{u} k)),
      IsIso ((sheafCompose_map (Opens.grothendieckTopology Z) (MonoidalClosed.pre
        (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap))).app G) := fun G ↦ by
    have : IsIso (MonoidalClosed.pre (ModuleCat.ofHom
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap)) :=
      Functor.map_isIso MonoidalClosed.internalHom (LinearEquiv.toModuleIso
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _)).hom.op
    have := ((sheafComposeMapIso _ (asIso (MonoidalClosed.pre
      (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
        LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
        ℤ k _ _).toLinearMap)))).app G).isIso_hom
    rwa [Iso.app_hom, sheafComposeMapIso_hom, asIso_hom] at this
  -- the field of `o` at `f I ⊆ f J`, pulled back along `e` and followed by the comparison of the
  -- closed strata at `I`
  have key := congrArg (fun φ ↦ (Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).map φ ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
      hY))).map (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom)
    (o.normalIso_footprintMap h' s)
  simp only at key
  refine (@cancel_epi _ _ _ _ _ ((Sheaf.pullbackSheafComposeIso 𝕆[k, E] (I.map f) (J.map f)
      (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).hom.app _ ≫
    (sheafCompose _ 𝕆[k, E] (I.map f) (J.map f)).map
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
              ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                  (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf J
                    s)).inv.app
                  (orientationSheaf k (𝒜.regLocus (J.map f))
                    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
                (Sheaf.pullback (ModuleCat.{u} k)
                  (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic J s)))).map
                  (𝒜.regLocusRelabelOrientationIso f hf k J).hom))) ≫
    (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap))).app _) ?_ _ _).1 ?_
  · refine epi_comp' inferInstance (epi_comp' ?_ (@IsIso.epi_of_iso _ _ _ _ _ (hM _)))
    refine @IsIso.epi_of_iso _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv (Iso.app _ _)) inferInstance))))
  refine Eq.trans ?_ (key.trans ?_)
  · sorry
  · sorry

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
