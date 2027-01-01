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

end TauCeti.ImplicitAtlasWithBoundary

end
