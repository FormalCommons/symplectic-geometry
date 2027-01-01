/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceBoundaryAtlas
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.BaseChange.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose

/-!
# Draft
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

theorem regZeroSetOverlap_untwisted_boundary_square {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)).app
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app _ ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint
            h)).hom.app _ ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _)) =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)).hom.app _ ≫
      (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).map
            (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app _) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app _ := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [regZeroSetOrientationSheafUntwistedBoundaryMap_def]
  dsimp only [regZeroSetOrientationSheaf, Functor.comp_obj]
  simp only [Functor.map_comp, Category.assoc]
  -- move `δ_I` to the front of the right side
  rw [← Sheaf.map_pullbackCompIsoOfEq_inv_naturality_assoc,
    ← Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
  congr 1
  -- paste the squares of `ι_P` and of the inclusions `P → Z_I → X_I^reg` into one square
  have hQ := Sheaf.pullbackPushforwardBaseChange_comp_app (ModuleCat.{w} k)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm
    (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
    (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))
  have hQp := congrArg (fun φ ↦ (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
    (φ ≫ (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _))) hQ
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at hQp
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hQp
  simp only [Functor.map_comp] at hQp
  rw [← reassoc_of% hQp]
  rw [Sheaf.pullbackPushforwardBaseChange_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc, Sheaf.pullbackCompIsoOfComm_hom_app]
  -- the two pastings of base change squares through the cube over `ι_L` and `j_I`
  have cube := Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq (ModuleCat.{w} k)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)
    (show (ofHom (ContinuousMap.subtypeVal _) ≫ ofHom (ContinuousMap.subtypeVal _)) ≫ _ = _ from
      by rw [Category.assoc, 𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I,
        reassoc_of% (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm])
    (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h).symm
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint
      h).symm
    (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))
  -- the identifications of the iterated pullbacks through the two composites agree
  have key : ∀ {W Y₁ Y₂ Z : TopCat.{w}} {f₁ : W ⟶ Y₁} {g₁ : Y₁ ⟶ Z} {f₂ : W ⟶ Y₂}
      {g₂ : Y₂ ⟶ Z} {u : W ⟶ Z} (e₁ : f₁ ≫ g₁ = u) (e₂ : f₂ ≫ g₂ = u)
      (G : Z.Sheaf (ModuleCat.{w} k)),
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) e₁).hom.app G ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) e₂).inv.app G =
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := f₁) (g := g₁) rfl).hom.app G ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (e₂.trans e₁.symm)).inv.app G := by
    intros; subst_vars; rfl
  rw [reassoc_of% key, key]
  exact cube.symm

theorem pullbackSheafComposeIso_inv_app_comp_regZeroSetOrientationSheafBoundaryMap
    (I J : Finset A) :
    (Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))))).inv.app (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetTwistedOrientationSheaf k I) =
    (sheafCompose _ 𝕆ₑ[k, E] I).map
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) ≫
      (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I) _).hom ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map
        ((Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (ofHom (ContinuousMap.subtypeVal
          ((Opens.map
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J) :
            Set (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I))))).inv.app
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) := by
  rw [regZeroSetOrientationSheafBoundaryMap_def, Functor.map_comp, Category.assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app,
    Functor.map_comp, Category.assoc]
  rfl

open SymplecticGeometry.IsNormalCoordinate in
noncomputable def regZeroSetOverlapSliceOrientationSheafBoundaryMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceOrientationSheaf k h ⟶
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationSheaf k h) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  (sheafCompose _ 𝕆ₑ[k, E] I).map
      ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
          ((eqToHom (orientationSheaf_congr k
              (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
                (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
              (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
              (𝒜.isNormalCoordinate_regLocusSlice h)
              (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)) ≫
            (letI :=
              (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
            orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
                (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
              𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf)) ≫
            (Sheaf.pushforward (ModuleCat.{w} k)
                (ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
              (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
                  h)).hom) ≫
        (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app
          _) ≫
    (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
      _).hom

open SymplecticGeometry.IsNormalCoordinate in
theorem regZeroSetOverlapSliceOrientationSheafBoundaryMap_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
      letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
        h).chartedSpace
      (sheafCompose _ 𝕆ₑ[k, E] I).map
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
              ((eqToHom (orientationSheaf_congr k
                  (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
                    (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
                  (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
                  (𝒜.isNormalCoordinate_regLocusSlice h)
                  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)) ≫
                (letI :=
                  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
                orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
                    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
                  𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf)) ≫
                (Sheaf.pushforward (ModuleCat.{w} k)
                    (ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
                  (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                    (modelWithCornersHalfSpaceOrSelf
                      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                    (modelWithCornersHalfSpaceOrSelf
                      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
                    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
                      h)).hom) ≫
            (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
              (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app
              _) ≫
        (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
          _).hom :=
  (rfl)

theorem regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom ≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).map
            (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app _) ≫
        (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app _ =
      𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf ≫
        (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso
            k h).hom := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  -- the left side: move the twist out past the raw boundary map and the base change morphisms
  rw [regZeroSetOverlapSliceOrientationIso_hom]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h))]
  erw [𝒜.pullbackSheafComposeIso_inv_app_comp_regZeroSetOrientationSheafBoundaryMap k I J]
  -- the twist moved past the pullback along `p` and the base change morphism of `ι_L`, `ι_P`
  have hB : ∀ {G H H'} (Y : G ⟶ (Sheaf.pushforward (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).obj H)
      (Z : (sheafCompose _ 𝕆ₑ[k, E] I).obj H ⟶ H'),
      (Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapHom h)).inv.app G ≫
          (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
            ((sheafCompose _ 𝕆ₑ[k, E] I).map Y ≫
              (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
                (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I) H).hom ≫
              (Sheaf.pushforward (ModuleCat.{w} k)
                (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map Z) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app H' =
        (sheafCompose _ 𝕆ₑ[k, E] I).map
            ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map Y ≫
              (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
                (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app H) ≫
          (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J) _).hom ≫
          (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
            ((Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).inv.app H ≫
              (Sheaf.pullback (ModuleCat.{w} k)
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).map Z) := by
    intro G H H' Y Z
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      Sheaf.pullbackPushforwardBaseChange_naturality,
      Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app_assoc]
    simp only [Functor.map_comp, Category.assoc]
  erw [hB]
  -- the right side: the boundary map of `Y_IJ` through the footprint map `ψ` (the untwisted
  -- square on the slice), the isomorphism along `ψ'` cancelled against its inverse
  rw [regZeroSetOverlapSliceOrientationSheafBoundaryMap_def,
    ← 𝒜.orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap
      k h hf,
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso_hom]
  have n1 := congrArg (sheafCompose _ 𝕆ₑ[k, E] I).map
    (Sheaf.pullbackPushforwardBaseChange_naturality (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
          h)).hom)
  have n2 := Sheaf.pushforwardSheafComposeIso_hom_naturality 𝕆ₑ[k, E] I
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
    ((Sheaf.pullback (ModuleCat.{w} k)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
          h)).hom)
  have hL := congrArg (sheafCompose _ 𝕆ₑ[k, E] I).map
    (𝒜.regZeroSetOverlap_untwisted_boundary_square k h)
  simp only [Functor.map_comp, Category.assoc] at n1 hL ⊢
  rw [reassoc_of% n1, reassoc_of% n2]
  have n3 : (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((sheafCompose _ 𝕆ₑ[k, E] I).map ((Sheaf.pullback (ModuleCat.{w} k)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
              h)).hom)) ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((sheafCompose _ 𝕆ₑ[k, E] I).map ((Sheaf.pullback (ModuleCat.{w} k)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
              h)).inv)) = 𝟙 _ := by
    simp only [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n3, ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc, reassoc_of% hL]
  congr 1
  erw [← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I),
    ← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I),
    ← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I)]
  congr 1
  congr 1
  erw [Functor.map_comp (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h))]
  simp only [Category.assoc]
  rfl

theorem isHom_regZeroSetOverlapSliceOrientationSheafBoundaryMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    EquivariantStructure.IsHom (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationEquivariantStructure
          k h).pushforward (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J))
      (𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf) := by
  -- the boundary map of `Y_IJ` on `L` is the raw boundary map conjugated by the isomorphisms
  have hsq := 𝒜.regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    k h hf
  rw [← Functor.mapIso_hom, ← Iso.comp_inv_eq, Functor.mapIso_inv] at hsq
  rw [← hsq]
  have h1 := 𝒜.isHom_regZeroSetOverlapSliceOrientationIso_hom k h
  have hBCP := EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure k I)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm
    (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
    (𝒜.ofHom_subtypeVal_regZeroSetOverlapAct J I)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct J I)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I)
  have hR := (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I).restrict _
    (𝒜.mapsTo_regZeroSetAct_map_footprintInter J I)
  rw [EquivariantStructure.restrict_def, EquivariantStructure.restrict_def] at hR
  rw [EquivariantStructure.restrict_def] at h1
  have h2 := ((hR.comp hBCP).comap (Finset.restrict₂MonoidHom Γ h)).pullback _
    (𝒜.regZeroSetOverlapHom_restrictAction h)
  have h3 := EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app
    (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
      k I).pullback _
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct
        J I)).comap (Finset.restrict₂MonoidHom Γ h))
    (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)
    (fun g ↦ 𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I
      (Finset.restrict₂MonoidHom Γ h g))
    (𝒜.regZeroSetOverlapHom_restrictAction h)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom_restrictAction h)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
  -- restricting the group along `Γ_J → Γ_I` commutes with the pushforward along `ι_P`
  have hc : (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
      k I).pullback _
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct
        J I)).pushforward _ (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I)).comap
        (Finset.restrict₂MonoidHom Γ h) =
      ((((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
        k I).pullback _
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct
          J I)).comap (Finset.restrict₂MonoidHom Γ h)).pushforward _
        (fun g ↦ 𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I
          (Finset.restrict₂MonoidHom Γ h g))) :=
    EquivariantStructure.ext (funext fun g ↦ by
      rw [EquivariantStructure.comap_iso, EquivariantStructure.pushforward_iso,
        EquivariantStructure.pushforward_iso, EquivariantStructure.pushforwardIso_def,
        EquivariantStructure.pushforwardIso_def, EquivariantStructure.comap_iso]
      rfl)
  rw [← hc] at h3
  have h4 := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isHom_regZeroSetOverlapSliceOrientationIso_hom
    k h).inv.pushforward _ (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
  rw [EquivariantStructure.restrict_def] at h4
  exact h1.comp (h2.comp (h3.comp h4))

end TauCeti.ImplicitAtlasWithBoundary

end
