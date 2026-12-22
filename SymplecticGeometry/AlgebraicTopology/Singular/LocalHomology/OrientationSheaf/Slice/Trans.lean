/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.SliceOfSlice
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# The slice isomorphism of sheaves through a slice of a slice

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, and cut `C` out of `T` in two steps (`Geometry/Manifold/LocallyFlat/SliceOfSlice.lean`):
the first component of `ν` is a normal coordinate of the first slice `C₁ ⊇ C`
(`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_fstSlice`), the second component is
one of the second slice `C₂ ⊆ C₁`
(`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_sndSlice`),
and `φ : C₂ ≃ₜ C` is `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph`. Write
`L₁ = k ⊗ o_F₁`, `L₂ = k ⊗ o_F₂`, `L = k ⊗ o_(F₁ × F₂)`, `ψ = φ⁻¹ : C → C₂`, and `i : C → T`,
`i₁ : C₁ → T`, `i₂ : C₂ → C₁` for the inclusions, so that `i = i₁ ∘ i₂ ∘ ψ`
(`SymplecticGeometry.IsNormalCoordinate.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal`). The first
slice is charted by `isNormalCoordinate_fstSlice`, and the second by `isNormalCoordinate_sndSlice`
on the charted first slice, which is `IsNormalCoordinate.sndSliceChartedSpace` by
`IsNormalCoordinate.sndSliceChartedSpace_def`.

This file builds, from the slice isomorphisms of the two steps, an isomorphism of sheaves of
`k`-modules on `C`

`Hom_k(L, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I₂`

(`SymplecticGeometry.IsNormalCoordinate.twoStepSliceOrientationSheafIso`, with
`twoStepSliceOrientationSheafIso_def` and `twoStepSliceOrientationSheafIso_hom`). It is the
composite of the following steps, each with the lemma that reads it on stalks. The steps up to
the slice isomorphism of the first slice, with the twist by `L₂` moved past `ψ^*`, make up
`SymplecticGeometry.IsNormalCoordinate.twoStepSliceFstIso`
`Hom_k(L, i^* (orientationSheaf k T I)) ≅ ψ^* Hom_k(L₂, i₂^* (orientationSheaf k C₁))`, which
`IsNormalCoordinate.stalkCompIso_hom_stalkPullbackIso_inv_stalkFunctor_map_twoStepSliceFstIso_hom`
reads on stalks at the points of `C` in the manifold interior of `T`: a germ, read as a linear
map `f : L → (orientationSheaf k T I)_y`, goes to the map that sends `l₂` to the element that
the stalk isomorphism of the first slice attaches to `l₁ ↦ f (c (l₁ ⊗ l₂))`, for
`c = baseChangeOrientationModuleCrossEquiv k F₁ F₂`.

* The twist `Hom(L, -) ≅ Hom(L₁ ⊗ L₂, -)` by Tau Ceti's
  `TauCeti.baseChangeOrientationModuleCrossEquiv k F₁ F₂ : L₁ ⊗ L₂ ≃ L`: `sheafComposeMapIso` of
  the image of the isomorphism under Mathlib's `CategoryTheory.MonoidalClosed.internalHom`,
  whose `hom` is `sheafCompose_map` of `MonoidalClosed.pre` (`sheafComposeMapIso_hom`)
  (`TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply`).
* The currying `Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))`,
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`
  (`TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp`).
* The pullbacks composed, `i^* ≅ ψ^* (i₁ ∘ i₂)^* ≅ ψ^* i₂^* i₁^*`, by Tau Ceti's
  `TopCat.Sheaf.pullbackCompIsoOfEq`
  (`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app` and its
  variant `..._of_comp_eq`).
* The twist by `L₁` moved past the pullbacks along `ψ` and `i₂`, and the twist by `L₂` past the
  pullback along `ψ`, by `TopCat.Sheaf.pullbackSheafComposeIso`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackSheafComposeComparison_app_hom`, and
  `stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv` for its inverse).
* `ψ^* i₂^*` of the slice isomorphism of the first step,
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`, and then `ψ^*` of that of the
  second step
  (`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom`,
  with `TopCat.Sheaf.stalkPullbackIso_hom_naturality` for the pullbacks).
* The pullback along `ψ` identified with the pushforward along `φ`: `ψ^* ≅ ψ^* 𝟙_*` by the
  inverse of `TopCat.Sheaf.pushforwardId`
  (`TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward`), the base change
  isomorphism `ψ^* 𝟙_* ≅ φ_* 𝟙^*` of the square `𝟙 ≫ 𝟙 = φ ≫ ψ` (from Mathlib's
  `TopCat.isoOfHomeo`),
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIso`
  (`TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`), and `φ_* 𝟙^* ≅ φ_*` by Tau
  Ceti's `TopCat.Sheaf.pullbackIdIso`
  (`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app`).
* The transport along `φ`, `SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph`
  (`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`).

On stalks at a point of `C` in the manifold interior of `T`, these steps follow the stalk
isomorphisms of
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq_fstSlice_sndSlice`
(`OrientationSheaf/Slice/TransStalk.lean`), in the order `F₁`, `F₂`, slice.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ : Type w} [NormedAddCommGroup F₁] {F₂ : Type w} [NormedAddCommGroup F₂]
  {ν : T → F₁ × F₂} {C : Set T} (h : IsNormalCoordinate I I₂ ν C)

/-- The inverse `ψ : C → C₂` of `IsNormalCoordinate.sndSliceHomeomorph`, followed by the
inclusions `C₂ → C₁ → T`, is the inclusion `C → T`. -/
theorem ofHom_sndSliceHomeomorph_symm_comp_subtypeVal :
    TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap ≫
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice) ≫
          TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) =
      TopCat.ofHom (ContinuousMap.subtypeVal C) := by
  ext x
  simp [sndSliceHomeomorph_symm_apply]

variable [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] (k : Type w) [CommRing k]

/-- **The first step of the slice isomorphism through a slice of a slice.** Let `ν : T → F₁ × F₂`
be a normal coordinate of `C`, with the first slice `C₁`, the second slice `C₂ ⊆ C₁`, the inclusions
`i : C → T` and `i₂ : C₂ → C₁`, and `ψ : C → C₂` the inverse of
`IsNormalCoordinate.sndSliceHomeomorph`. This is the isomorphism of sheaves of `k`-modules on `C`

`Hom_k(k ⊗ o_(F₁ × F₂), i^* (orientationSheaf k T I)) ≅
  ψ^* Hom_k(k ⊗ o_F₂, i₂^* (orientationSheaf k C₁))`

made of the twist by `baseChangeOrientationModuleCrossEquiv k F₁ F₂`, the currying
`sheafComposeIhomTensorIso`, the composition of the pullbacks along `C → C₂ → C₁ → T`, the twists
moved past the pullbacks (`TopCat.Sheaf.pullbackSheafComposeIso`) and the slice isomorphism of the
first step pulled back to `C` and twisted by `k ⊗ o_F₂`
(`IsNormalCoordinate.twoStepSliceFstIso_def`). -/
def twoStepSliceFstIso :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
            (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂)))) :=
  letI := h.chartedSpace
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  (sheafComposeMapIso _ (internalHom.mapIso
      (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toModuleIso.op)).app _ ≪≫
    (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
      (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).app _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).mapIso
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).mapIso
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).symm.app (orientationSheaf k T I) ≪≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app
              (orientationSheaf k T I))) ≪≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
          ((TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).symm.app _ ≪≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).mapIso
              (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k))) ≪≫
    (TopCat.Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _

theorem twoStepSliceFstIso_def :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    h.twoStepSliceFstIso k =
      (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toModuleIso.op)).app _ ≪≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).app _ ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).mapIso
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).mapIso
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).symm.app
                (orientationSheaf k T I) ≪≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app
                  (orientationSheaf k T I))) ≪≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ ≪≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).symm.app _ ≪≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).mapIso
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k))) ≪≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).symm.app _ :=
  (rfl)

/-- The morphism of `twoStepSliceFstIso` is the composite of those of its steps: the twist by
`baseChangeOrientationModuleCrossEquiv k F₁ F₂`, the currying `sheafComposeIhomTensorIso`, the
twisted inverses of the compositions of pullbacks, the inverses of the comparisons
`pullbackSheafComposeIso` and the pulled back slice isomorphism of the first step. -/
theorem twoStepSliceFstIso_hom :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.twoStepSliceFstIso k).hom =
      (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toModuleIso.op)).hom.app _ ≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ :=
  (rfl)

/-- **The slice isomorphism through a slice of a slice.** Let `ν : T → F₁ × F₂` be a normal
coordinate of `C`, cut out in two steps through the first slice `C₁` and the second slice `C₂`,
with `φ : C₂ ≃ₜ C` (`IsNormalCoordinate.sndSliceHomeomorph`). Then the pullback of
`orientationSheaf k T I` along the inclusion `C → T`, twisted by `Hom_k(k ⊗ o_(F₁ × F₂), -)`, is
isomorphic to `orientationSheaf k C I₂`, through the slice isomorphisms
`IsNormalCoordinate.sliceOrientationSheafIso` of the two steps.

It is the composite of the first step `IsNormalCoordinate.twoStepSliceFstIso` (the twist by
`baseChangeOrientationModuleCrossEquiv k F₁ F₂`, the currying `sheafComposeIhomTensorIso`, the
composition of the pullbacks along `C → C₂ → C₁ → T`, the twists moved past the pullbacks and the
slice isomorphism of the first slice pulled back to `C` and twisted by `k ⊗ o_F₂`), the slice
isomorphism of the second step pulled back to `C`, the identification of the pullback along `φ⁻¹`
with the pushforward along `φ`, and the transport `orientationSheafPushforwardIsoOfIsHomeomorph`
along `φ` (`IsNormalCoordinate.twoStepSliceOrientationSheafIso_def`). -/
def twoStepSliceOrientationSheafIso :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≅
      orientationSheaf k C I₂ :=
  letI := h.chartedSpace
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  letI := h.isNormalCoordinate_sndSlice.chartedSpace
  h.twoStepSliceFstIso k ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
      (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k) ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
      ((TopCat.Sheaf.pushforwardId (ModuleCat.{w} k)).symm.app
        (orientationSheaf k h.sndSlice I₂)) ≪≫
    (TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
      ((Category.comp_id _).trans (TopCat.isoOfHomeo (X := TopCat.of h.sndSlice)
        (Y := TopCat.of C) h.sndSliceHomeomorph).hom_inv_id.symm)
      Topology.IsInducing.id
      h.sndSliceHomeomorph.isInducing h.sndSliceHomeomorph.surjective).app
      (orientationSheaf k h.sndSlice I₂) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom h.sndSliceHomeomorph.toContinuousMap)).mapIso
      ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) _).app (orientationSheaf k h.sndSlice I₂)) ≪≫
    orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ h.sndSliceHomeomorph.toContinuousMap
      h.sndSliceHomeomorph.isHomeomorph

theorem twoStepSliceOrientationSheafIso_def :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := h.isNormalCoordinate_sndSlice.chartedSpace
    h.twoStepSliceOrientationSheafIso k =
      h.twoStepSliceFstIso k ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
          (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k) ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).mapIso
          ((TopCat.Sheaf.pushforwardId (ModuleCat.{w} k)).symm.app
            (orientationSheaf k h.sndSlice I₂)) ≪≫
        (TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
          ((Category.comp_id _).trans (TopCat.isoOfHomeo (X := TopCat.of h.sndSlice)
            (Y := TopCat.of C) h.sndSliceHomeomorph).hom_inv_id.symm)
          Topology.IsInducing.id
          h.sndSliceHomeomorph.isInducing h.sndSliceHomeomorph.surjective).app
          (orientationSheaf k h.sndSlice I₂) ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.toContinuousMap)).mapIso
          ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) _).app
            (orientationSheaf k h.sndSlice I₂)) ≪≫
        orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ h.sndSliceHomeomorph.toContinuousMap
          h.sndSliceHomeomorph.isHomeomorph :=
  (rfl)

/-- The morphism of `twoStepSliceOrientationSheafIso` is the composite of those of its steps:
the first step `twoStepSliceFstIso`, the pulled back slice isomorphism of the second step, the
inverse of `TopCat.Sheaf.pushforwardId`, the base change isomorphism of the square
`𝟙 ≫ 𝟙 = φ ≫ φ⁻¹` (whose `hom` is `TopCat.Sheaf.pullbackPushforwardBaseChange`),
`TopCat.Sheaf.pullbackIdIso` and the transport along `φ`. -/
theorem twoStepSliceOrientationSheafIso_hom :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := h.isNormalCoordinate_sndSlice.chartedSpace
    (h.twoStepSliceOrientationSheafIso k).hom =
      (h.twoStepSliceFstIso k).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
          (h.isNormalCoordinate_sndSlice.sliceOrientationSheafIso k).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
          ((TopCat.Sheaf.pushforwardId (ModuleCat.{w} k)).inv.app
            (orientationSheaf k h.sndSlice I₂)) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
          ((Category.comp_id _).trans (TopCat.isoOfHomeo (X := TopCat.of h.sndSlice)
            (Y := TopCat.of C) h.sndSliceHomeomorph).hom_inv_id.symm)
          Topology.IsInducing.id
          h.sndSliceHomeomorph.isInducing h.sndSliceHomeomorph.surjective).hom.app
          (orientationSheaf k h.sndSlice I₂) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.toContinuousMap)).map
          ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) _).hom.app
            (orientationSheaf k h.sndSlice I₂)) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂
          h.sndSliceHomeomorph.toContinuousMap h.sndSliceHomeomorph.isHomeomorph).hom :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- The point of the first slice that matches a point `y` of `C`, through
`IsNormalCoordinate.sndSliceHomeomorph` and the inclusion `C₂ → C₁`, is `y` in `T`. -/
theorem coe_subtypeVal_sndSliceHomeomorph_symm_apply (y : C) :
    ((TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
      (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) : h.fstSlice) : T) = y := by
  simp [sndSliceHomeomorph_symm_apply]

open TopCat.Sheaf in
omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- On stalks at `y`, the inverses of the compositions of pullbacks
`i^* ≅ ψ^* (i₁ ∘ i₂)^* ≅ ψ^* i₂^* i₁^*` of the first step of `twoStepSliceOrientationSheafIso`,
read through `TopCat.Sheaf.stalkPullbackIso`, are the identity of the stalk of `F` at `y`. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans
    (F : (TopCat.of T).Sheaf (ModuleCat.{w} k)) (y : C) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
      F y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app F ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app F)).hom =
      eqToHom (congrArg F.presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) F
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj F)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) ⋙
            TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj F)
          y).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality,
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_assoc]

omit [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂] in
/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans` for the
orientation sheaf of `T`, with the identifications of stalks inverted. -/
private theorem stalkFunctor_map_pullbackCompIsoOfEq_inv_trans_comp_stalkPullbackIso_inv (y : C) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) ⋙
            TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
              (orientationSheaf k T I)) y).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj (orientationSheaf k T I))
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))
          (orientationSheaf k T I) (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).inv =
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) y).inv ≫
        eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm) := by
  -- the inverses cancelled by a computation with variable objects, since the objects of the two
  -- sides agree only up to unfolding `Functor.comp_obj` and the points of the stalks
  have key {V V' W X Y Z : ModuleCat.{w} k} (d : V ≅ W) (E : V ⟶ V') (A : W ⟶ X) (a : Y ≅ X)
      (b : Z ≅ Y) (c : V' ≅ Z) (e : d.hom ≫ A = E ≫ c.hom ≫ b.hom ≫ a.hom) :
      A ≫ a.inv ≫ b.inv ≫ c.inv = d.inv ≫ E := by
    rw [← cancel_epi d.hom, reassoc_of% e]; simp
  exact key _ _ _ _ _ _
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_trans h k
      (orientationSheaf k T I) y)

open TopCat.Sheaf in
omit [FiniteDimensional ℝ E₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] in
/-- On stalks at `y`, read as linear maps from `k ⊗ o_F₁` through `stalkCompIso` and the
inverses of `stalkPullbackIso`, the twisted compositions of pullbacks and the comparisons
`pullbackSheafComposeIso` for `k ⊗ o_F₁` along `ψ` and `i₂` change nothing. -/
private theorem stalkFunctor_map_twistedPullbacks_comp_stalkCompIso_hom (y : C) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
              (orientationSheaf k T I))).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
        (X := TopCat.of h.fstSlice) (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
            (orientationSheaf k T I)).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))).map
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice)) (orientationSheaf k T I)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).inv =
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (X := TopCat.of C) y
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T I)).presheaf).hom ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁))).map
          ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
            eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
              (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
                y).symm)) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  -- `erw`: the sheaves in the composite agree with those of the stalk lemmas only up to
  -- unfolding `Functor.comp_obj` and `sheafCompose_obj_obj`, and so do the composites below
  erw [stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc]
  erw [stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc]
  congr 1
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact stalkFunctor_map_pullbackCompIsoOfEq_inv_trans_comp_stalkPullbackIso_inv h k y

/-- On stalks at a point `y` of `C` in the manifold interior of `T`, the part of
`twoStepSliceFstIso` twisted by `k ⊗ o_F₂` sends a germ, read as a linear map
`k ⊗ o_F₁ → (orientationSheaf k T I)_y`, to the element that the stalk isomorphism of the first
slice attaches to it. -/
private theorem stalkPullbackIso_inv_stalkFunctor_map_twistedFstSliceIso_hom (y : C)
    (hyT : letI := h.chartedSpace; letI := h.isNormalCoordinate_fstSlice.chartedSpace
      ((TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) : h.fstSlice) : T) ∈
        I.interior T)
    (hy : letI := h.chartedSpace; letI := h.isNormalCoordinate_fstSlice.chartedSpace
      TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) ∈
        (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
    (t : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
        (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv
      ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
          (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))) y).inv
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)).hom t)) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)) hyT hy)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
            (X := TopCat.of C) y
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                (orientationSheaf k T I)).presheaf).hom t ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
          eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
          (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
            y).symm)).hom) := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have hM1 :
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app
                (orientationSheaf k T I) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app
                  (orientationSheaf k T I))) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app _).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)))
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
              (orientationSheaf k T I))).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)) _
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
            (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))).map
        (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom.hom := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
    -- `erw`: the pulled back sheaves agree with those of the lemma up to `Functor.comp_obj`
    erw [TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc,
      TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc,
      TopCat.Sheaf.stalkPullbackIso_inv_naturality]
  refine (ConcreteCategory.congr_hom hM1 t).trans
    ((h.isNormalCoordinate_fstSlice.stalkFunctor_map_sliceOrientationSheafIso_hom k ⟨_, hy⟩
      _).trans
      (congrArg _ (congrArg ModuleCat.Hom.hom ?_)))
  exact ConcreteCategory.congr_hom
    (stalkFunctor_map_twistedPullbacks_comp_stalkCompIso_hom h k y) t

/-- **The first step of the slice isomorphism through a slice of a slice, on stalks.** At a point
`y` of `C` in the manifold interior of `T`, read a germ of
`Hom_k(k ⊗ o_(F₁ × F₂), i^* (orientationSheaf k T I))` at `y` as a linear map
`f : k ⊗ o_(F₁ × F₂) → (orientationSheaf k T I)_y`, through `TopCat.Presheaf.stalkCompIso` and
the inverse of `TopCat.Sheaf.stalkPullbackIso`, and read its image under `twoStepSliceFstIso`
as a linear map `k ⊗ o_F₂ → (orientationSheaf k C₁)_{x₁}` in the same way, along `ψ` and then
along the inclusion `C₂ → C₁`, where `x₁ = i₂ (ψ y)` is the point of `C₁` that matches `y`.
That map sends `l₂` to the element that the stalk isomorphism of the first slice at `x₁`,
`orientationSheafStalkEquiv` of `isNormalCoordinate_fstSlice` with the factor `k ⊗ o_F₁`
cancelled (`Module.Invertible.linearMapEquivOfEquivTensor`), attaches to
`l₁ ↦ f (c (l₁ ⊗ l₂))`, where `c = baseChangeOrientationModuleCrossEquiv k F₁ F₂` and the value of
`f` is moved from the stalk at `y` to the stalk at the equal point `x₁` of `T` by `eqToHom`
(the two points agree only propositionally, through
`IsNormalCoordinate.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal`). In the notation of
`Module.Invertible.linearMapEquivOfEquivTensor_congr_assoc_apply`, the right side is its `g` for
`e₁` the stalk isomorphism of the first slice. -/
theorem stalkCompIso_hom_stalkPullbackIso_inv_stalkFunctor_map_twoStepSliceFstIso_hom (y : C)
    (hy : (y : T) ∈ I.interior T)
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂))))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj y)) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
          (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))).presheaf).hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            (h.twoStepSliceFstIso k).hom.hom s)) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
        (orientationSheaf k h.fstSlice (𝓘(ℝ, F₂).prod I₂))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y)).inv).hom =
      (Module.Invertible.linearMapEquivOfEquivTensor
          (h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
            (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice)
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y))
            ((h.coe_subtypeVal_sndSliceHomeomorph_symm_apply y).symm ▸ hy)
            ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2
              ((h.coe_subtypeVal_sndSliceHomeomorph_symm_apply y).symm ▸ hy)))).toLinearMap ∘ₗ
        (TensorProduct.curry
          ((((TopCat.Presheaf.stalkCompIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (F₁ × F₂)))) (X := TopCat.of C) y
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                  (orientationSheaf k T I)).presheaf).hom s ≫
            (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
            eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
              (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal
                y).symm)).hom) ∘ₗ
            (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toLinearMap)).flip := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have key {P Q R S U : (TopCat.of C).Sheaf (ModuleCat.{w} k)} (a : P ⟶ Q) (b : Q ⟶ R)
      (c : R ⟶ S) (d : S ⟶ U) (s) :
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map (a ≫ b ≫ c ≫ d).hom s =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map d.hom
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map c.hom
            ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map b.hom
              ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map a.hom s))) := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
      ConcreteCategory.comp_apply]
  refine LinearMap.ext fun l₂ ↦ ?_
  rw [twoStepSliceFstIso_hom]
  -- `erw` here and below: the sheaves of the steps agree with those of `key`, `key2` and the
  -- lemma of the first slice only up to unfolding `Functor.comp_obj` and `sheafCompose_obj_obj`
  erw [key]
  have key2 {Fs : (TopCat.of h.sndSlice).Sheaf (ModuleCat.{w} k)}
      {Q : (TopCat.of C).Sheaf (ModuleCat.{w} k)}
      (Gm : Q ⟶ (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).obj Fs) (z)
      (l₂ : ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)) :
      ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
        (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap y) Fs.presheaf).hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) _ y).inv
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
            ((TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
              (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap)).inv.app Fs).hom
            ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
              ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))).map Gm).hom
              z)))).hom l₂ =
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom h.sndSliceHomeomorph.symm.toContinuousMap) Fs y).inv
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map Gm.hom
            (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂)))
              y Q.presheaf).hom z).hom l₂)) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      TopCat.Sheaf.stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv,
      ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply (g := (TopCat.Presheaf.stalkCompIso _ _ _).hom),
      TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom]
    simp only [ConcreteCategory.comp_apply, ModuleCat.ihom_map_hom_apply]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [key2]
  -- the first slice, through the pullbacks
  erw [stalkPullbackIso_inv_stalkFunctor_map_twistedFstSliceIso_hom h k y]
  refine congrArg _ (LinearMap.ext fun l₁ ↦ ?_)
  refine congrArg (ConcreteCategory.hom ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) y).inv ≫
    eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk
      (ConcreteCategory.congr_hom h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal y).symm))) ?_
  -- the currying, then the twist by `baseChangeOrientationModuleCrossEquiv`
  have hB := fun z ↦ ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp
      (ModuleCat.of k (k ⊗[ℤ] orientationModule F₁)) (ModuleCat.of k (k ⊗[ℤ] orientationModule F₂))
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
        (orientationSheaf k T I)) (x := y)) z
  simp only [ConcreteCategory.comp_apply] at hB
  refine (congrArg (fun φ ↦ ModuleCat.Hom.hom (ModuleCat.Hom.hom φ l₂) l₁) (hB _)).trans ?_
  simp only [MonoidalClosed.ihomCurryIso_hom, ModuleCat.ihomCurry_hom_apply_hom_apply]
  rw [sheafComposeMapIso_hom]
  exact TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply
    (X := TopCat.of C) y _
    (baseChangeOrientationModuleCrossEquiv k F₁ F₂).toModuleIso.hom
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
      (orientationSheaf k T I)) s (l₁ ⊗ₜ l₂)

end IsNormalCoordinate

end SymplecticGeometry

end
