/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# Transport of the footprint compatibility of condition 3 along homeomorphisms

Let `σ` and `σ'` be cell-like stratifications of implicit atlases with boundary `𝒜` and `𝒜'`, and
`o` orientation data of `σ` over `k`. This file proves `normalIso_footprintMap_of_homeomorph`: the
equation of the field `normalIso_footprintMap` of `o` at `I ⊆ J` and `s` gives the same equation
for `σ'` at `I' ⊆ J'` and `s'`, with the line `o.line s`, for isomorphisms `N'_J`, `N'_I` of
condition 3 of `σ'` that are built from `o.normalIso J s` and `o.normalIso I s` along
homeomorphisms `θ_J : Y'_J' ≃ₜ Y_J` and `θ_I : Y'_I' ≃ₜ Y_I` of the closed strata. Precisely,
`N'_K` is, for `K = J, I`, inside the twist by `k ⊗ o_s`, a comparison
`α_K : j'^* o_(X'_K') ≅ θ_K^* j^* o_(X_K)` of the pulled back orientation sheaves of the regular
loci, then the move of the twist into `θ_K^*`, `θ_K^*` of `o.normalIso K s`, and a comparison
`β_K : θ_K^* o_(Y_K) ≅ o_(Y'_K')` of the orientation sheaves of the closed strata.

The hypotheses are a homeomorphism `φ : W' ≃ₜ W` of the parts of the slices in the closed
strata, which commutes with `θ_J` and the inclusions into the closed strata at `J` and `J'`
(`sqi`) and with `θ_I` and the footprint maps (`sqψ`), a morphism `m` of the twisted normal
factors, and the two slice comparisons: that of the closed strata (`hSR`), through `β_J`, `β_I`
and `m`, and that of the regular loci restricted to the closed strata (`hIR`), through `α_J`,
`α_I` and `m`.

The proof composes both sides of the equation on the left with an isomorphism of their sources,
made of the moves of the twists past `φ^*`, the square `sqi`, `α_J` and the precomposition with
`m`. The two composites are then the pullbacks along `φ` of the two sides of the field
`o.normalIso_footprintMap` at `I ⊆ J`, followed by the square `sqψ` and `β_I`. The moves of the
twist by `k ⊗ o_s` around the squares use
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app`. On the right
sides, the precomposition with `m` moves past the swap of the twists by
`CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app`, and the
swap pulled back along `φ` is
`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app`.

The relabelled stratification (`CellLike/Orientation/Relabel/Footprint.lean`) and the change of
poset (`CellLike/Orientation/Comap/Footprint.lean`) are the two cases; for the latter, `m` is the
identity.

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]
  {A' : Type u} [DecidableEq A'] {Γ' : A' → Type*} [∀ α, Group (Γ' α)]
  [∀ α, Finite (Γ' α)] {E' : A' → Type u} [∀ α, NormedAddCommGroup (E' α)]
  [∀ α, NormedSpace ℝ (E' α)] [∀ α, FiniteDimensional ℝ (E' α)]
  {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A' → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A', ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {X' : Type u} [TopologicalSpace X'] {bd' : Set X'} {d' : ℤ}
  {𝒜' : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X' bd' d'} {S' : Type*} [Preorder S']
  {dim' : S' → ℤ} {bdS' : LowerSet S'} (σ' : 𝒜'.CellLikeStratification S' dim' bdS')

namespace Orientation

variable (o : σ.Orientation k) {I J : Finset A} (h : I ⊆ J) (s : S) {I' J' : Finset A'}
  (h' : I' ⊆ J') (s' : S')
  (θJ : σ'.regStratumIic J' s' ≃ₜ σ.regStratumIic J s)
  (θI : σ'.regStratumIic I' s' ≃ₜ σ.regStratumIic I s)
  (φ : σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h' ≃ₜ
    σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)
  (sqi : ofHom φ.toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) =
    ofHom (ContinuousMap.subtypeVal (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')) ≫
      (isoOfHomeo (X := of _) (Y := of _) θJ).hom)
  (sqψ : ofHom φ.toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) =
    ofHom (𝒜'.regLocusSliceInterFootprint h'
        (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')) ≫
      (isoOfHomeo (X := of _) (Y := of _) θI).hom)
  (αJ : letI := 𝒜'.regLocusChartedSpace J'
    letI := 𝒜.regLocusChartedSpace J
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ'.regStratumIic J' s')))).obj
        (orientationSheaf k (𝒜'.regLocus J')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim J'))) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θJ).hom).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))))
  (αI : letI := 𝒜'.regLocusChartedSpace I'
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ'.regStratumIic I' s')))).obj
        (orientationSheaf k (𝒜'.regLocus I')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θI).hom).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))))
  (βJ : (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θJ).hom).obj
      ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k) ≅
    (σ'.isManifoldBoundaryPair_regStratumIic J' s').orientationSheaf k)
  (βI : (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θI).hom).obj
      ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) ≅
    (σ'.isManifoldBoundaryPair_regStratumIic I' s').orientationSheaf k)
  (NJ : letI := 𝒜'.regLocusChartedSpace J'
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ'.regStratumIic J' s')))).obj
          (orientationSheaf k (𝒜'.regLocus J')
            (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim J')))) ≅
      (σ'.isManifoldBoundaryPair_regStratumIic J' s').orientationSheaf k)
  (NI : letI := 𝒜'.regLocusChartedSpace I'
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ'.regStratumIic I' s')))).obj
          (orientationSheaf k (𝒜'.regLocus I')
            (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I')))) ≅
      (σ'.isManifoldBoundaryPair_regStratumIic I' s').orientationSheaf k)
  (hNJ : NJ.hom = (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map αJ.hom ≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (isoOfHomeo (X := of _) (Y := of _) θJ).hom).inv.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θJ).hom).map
        (o.normalIso J s).hom ≫
    βJ.hom)
  (hNI : NI.hom = (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map αI.hom ≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (isoOfHomeo (X := of _) (Y := of _) θI).hom).inv.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) θI).hom).map
        (o.normalIso I s).hom ≫
    βI.hom)
  (m : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J' \ I' : Finset A')) → E' α)) ⟶
    ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))) [IsIso m]
  (hSR : (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ.toContinuousMap)).map
        (σ.regStratumSliceNormalOrientationIso k h s).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜'.regLocusSliceInterFootprint h'
          (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')))).map βI.hom =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) (ofHom φ.toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k)) ≫
      (sheafCompose _ 𝕆[k, E](I, J)).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) sqi).hom.app
            ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.subtypeVal
              (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))
            (g := (isoOfHomeo (X := of _) (Y := of _) θJ).hom) rfl).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).map βJ.hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre m)).app
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).obj
          ((σ'.isManifoldBoundaryPair_regStratumIic J' s').orientationSheaf k)) ≫
      (σ'.regStratumSliceNormalOrientationIso k h' s').hom)
  (hIR : letI := 𝒜'.regLocusChartedSpace J'
    letI := 𝒜'.regLocusChartedSpace I'
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ.toContinuousMap)).map
        (𝒜.regLocusSliceInterNormalOrientationIso k h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜'.regLocusSliceInterFootprint h'
          (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')))).map αI.inv =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) (ofHom φ.toContinuousMap)).hom.app _ ≫
      (sheafCompose _ 𝕆[k, E](I, J)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).map αJ.inv) ≫
      (sheafCompose_map _ (MonoidalClosed.pre m)).app _ ≫
      (𝒜'.regLocusSliceInterNormalOrientationIso k h'
        (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')).hom)

include hNJ hNI hSR hIR in
/-- **The footprint compatibility of condition 3 transported along homeomorphisms.** Let `σ'` be
a cell-like stratification of an implicit atlas with boundary `𝒜'`, `I ⊆ J` for `𝒜` and
`I' ⊆ J'` for `𝒜'`, and `s`, `s'` strata of `σ` and `σ'`. Let `θ_J : Y'_J' ≃ₜ Y_J` and
`θ_I : Y'_I' ≃ₜ Y_I` be homeomorphisms of their closed strata, and `N'_J`, `N'_I` isomorphisms of
condition 3 of `σ'` with the line `o.line s`, given by `hNJ` and `hNI` as the composites of
comparisons `α_K` of the pulled back orientation sheaves of the regular loci, the move of the
twist into `θ_K^*`, `θ_K^*` of `o.normalIso K s`, and comparisons `β_K` of the orientation sheaves
of the closed strata. Let `φ : W' ≃ₜ W` be a homeomorphism of the parts of the slices in the
closed strata that commutes with `θ_J` and the inclusions (`sqi`) and with `θ_I` and the
footprint maps (`sqψ`), and `m` an isomorphism of the twisted normal factors, such that the slice
comparisons of the closed strata (`hSR`) and of the regular loci (`hIR`) correspond under these
maps. Then `N'_J` and `N'_I` satisfy the equation of the field `normalIso_footprintMap` of
orientation data of `σ'` at `I' ⊆ J'` and `s'`. -/
theorem normalIso_footprintMap_of_homeomorph :
    letI := 𝒜'.regLocusChartedSpace J'
    letI := 𝒜'.regLocusChartedSpace I'
    (sheafCompose _ 𝕆[k, E'](I', J')).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal
              (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).map NJ.hom) ≫
      (σ'.regStratumSliceNormalOrientationIso k h' s').hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J' \ I' : Finset A')) → E' α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        (𝒜'.regLocusSliceInterNormalOrientationIso k h'
          (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜'.regLocusSliceInterFootprint h'
              (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜'.regLocusSliceInterFootprint h'
          (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')))).map NI.hom := by
  let := 𝒜'.regLocusChartedSpace J'
  let := 𝒜'.regLocusChartedSpace I'
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- the field of `o` at `I ⊆ J`, pulled back along `φ` and followed by `β_I`
  have key := congrArg (fun χ ↦ (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ.toContinuousMap)).map χ ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜'.regLocusSliceInterFootprint h'
      (σ'.regLocusSliceFootprint_mem_regStratumIic_iff h' s')))).map βI.hom)
    (o.normalIso_footprintMap h s)
  simp only at key
  refine (@cancel_epi _ _ _ _ _ ((Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J)
      (ofHom φ.toContinuousMap)).hom.app _ ≫
    (sheafCompose _ 𝕆[k, E](I, J)).map
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom φ.toContinuousMap)).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h')))).map αJ.inv)) ≫
    (sheafCompose_map _ (MonoidalClosed.pre m)).app _) ?_ _ _).1 ?_
  · infer_instance
  refine Eq.trans ?_ (key.trans ?_)
  · -- the left sides: the slice comparison of the closed strata
    conv_rhs => rw [Functor.map_comp, Category.assoc, hSR]
    rw [Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
    simp only [Category.assoc]
    refine whisker_eq _ ?_
    -- the precomposition with `m` moved to the end
    rw [← NatTrans.naturality_assoc]
    simp only [← Functor.map_comp_assoc]
    refine eq_whisker (congrArg _ ?_) _
    -- what is left is an equation of sheaves on `W'`
    rw [hNJ]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    -- `α_J` cancels
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    simp only [Functor.comp_obj]
    -- the pullback of `normalIso J s` moved past the square of `φ`
    conv_rhs => rw [Functor.map_comp, Category.assoc,
      ← Sheaf.pullbackCompIsoOfComm_hom_app_assoc sqi,
      Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    simp only [Functor.map_comp, Category.assoc]
    -- the moves of the twist past the pullbacks around the square of `φ`
    rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app _ sqi]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
  · -- the right sides: the restricted slice comparison of the regular loci
    rw [hNI]
    conv_lhs => simp only [Functor.map_comp, Category.assoc]
    rw [Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    -- on the right, the precomposition with `m` moved past the swap of the twists, and then the
    -- rest of the identification of the sources
    simp only [Category.assoc]
    rw [Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app_assoc,
      Functor.map_comp (sheafCompose _ 𝕆[k, E](I, J)), Category.assoc]
    have nat := (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
      (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
      (J := Opens.grothendieckTopology
        (σ'.regStratumIic J' s' ↓∩ 𝒜'.regLocusSlice h'))).hom.naturality
    simp only [Functor.comp_map] at nat
    rw [reassoc_of% nat]
    -- the restricted slice comparison of the regular loci of `σ'`, by that of `σ`
    have hIR' := (Iso.eq_inv_comp (Iso.app
      (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) (ofHom φ.toContinuousMap)) _)).mpr hIR.symm
    rw [Iso.app_inv] at hIR'
    conv_rhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hIR']
    -- `α_I` cancels
    conv_rhs => simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    simp only [Functor.comp_obj]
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

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
