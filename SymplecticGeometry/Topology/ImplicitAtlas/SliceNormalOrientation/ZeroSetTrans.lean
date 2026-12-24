/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Trans
public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSetSliceTrans
import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# The composition law of the slice comparison on `W_IK`, for `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `W_IK ⊆ Z_K` for the regular
zeros of the slice of `X_K^reg` over `X_I^reg`, and similarly `W_JK ⊆ Z_K` and `W_IJ ⊆ Z_J`. For
`I ⊆ J`, the slice comparison over the regular zeros
`Φ^W_IJ = regZeroSetSliceNormalOrientationIso`, of type
`Hom(k ⊗ o(E_(J∖I)), 𝓕_J|_(W_IJ)) ≅ ψ_IJ^* 𝓕_I` with `𝓕_I = regZeroSetOrientationSheaf k I`, is
the pullback along the inclusion `W_IJ → C_IJ` of the slice comparison on `C_IJ`
(`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`).

This file proves that these comparisons compose:
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceNormalOrientationIso_trans_hom_eq`. With the
inclusion `j : W_IK → W_JK` and the restriction `q : W_IK → W_IJ` of `ψ_JK`
(`regZeroSetSliceFootprintRestrict`), the comparison `Φ^W_IK` is `j^* Φ^W_JK`, inside the twist by
`k ⊗ o(E_(J∖I))`, followed by `q^* Φ^W_IJ`, after the splitting of `k ⊗ o(E_(K∖I))` and the
currying of the internal hom: the same form as the composition law on the slices of the regular
loci, `regLocusSliceNormalOrientationIso_trans_hom_eq` (`SliceNormalOrientation/Trans.lean`).

The proof is at the level of sheaves: it pulls that law back along the inclusion `W_IK → C_IK`,
and matches the identifications of iterated pullbacks with
`TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp` and the twists moved past pullbacks with the
coherence lemmas of `TopCat.Sheaf.pullbackSheafComposeIso` in
`SymplecticGeometry.Topology.Sheaves.Compose`.
It is first proved for a variable natural transformation into `Hom(Λ₁ ⊗ Λ₂, -)` in place of the
splitting followed by the cross identification, whose composite with the currying is well typed
only up to unfolding.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definitions 4.1.1–4.1.3 (the implicit atlas, its slices and the orientation sheaf) and
  Definition A.6.2 (the orientation sheaf).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

variable (k : Type w) [CommRing k]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_p₁ : (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
    TopCat.ofHom
      (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK))) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)) =
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))) := by
  rw [Category.assoc, TopCat.ofHom_inclusion_comp_ofHom_subtypeVal]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_w₄ : TopCat.ofHom
    (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
      TopCat.ofHom (𝒜.regZeroSetSliceInclusion hJK) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)) =
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))) := by
  rw [← Category.assoc, ← 𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK,
    Category.assoc, TopCat.ofHom_inclusion_comp_ofHom_subtypeVal]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_w₁ : TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
    TopCat.ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprint hJK) =
    (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) := by
  rw [Category.assoc, 𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_w₂ : TopCat.ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) ≫
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion hIJ) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) =
    (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) := by
  rw [← Category.assoc,
    𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_hm₂ : (TopCat.ofHom
    (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
      TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)) =
    (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) := by
  rw [𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK, Category.assoc,
    𝒜.ofHom_subtypeVal_regZeroSetSlice_comp hIJ, (𝒜.trans_w₂ hIJ hJK)]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_w₃ : TopCat.ofHom
    (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
      TopCat.ofHom (𝒜.regZeroSetSliceInclusion hJK) ≫
        TopCat.ofHom (𝒜.regLocusSliceFootprint hJK) =
    (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) := by
  rw [← Category.assoc, ← 𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK,
    Category.assoc, (𝒜.trans_w₁ hIJ hJK)]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_hm : (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
    TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ) =
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK)) := by
  rw [Category.assoc, 𝒜.ofHom_regLocusSliceFootprintRestrict_comp]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: an equation of maps of
`TopCat` between the slices and their regular zeros. -/
private theorem trans_hw : TopCat.ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) ≫
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion hIJ) ≫ TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ) =
    TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK)) := by
  rw [← Category.assoc, 𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion,
    Category.assoc, 𝒜.ofHom_regLocusSliceFootprintRestrict_comp]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: for a sheaf `F` on
`X_K^reg`, the two identifications of pullbacks of `F` to `W_IK` that the composition law produces,
one through `C_IK` and one through `W_JK`, agree. Both are composites of the canonical
isomorphisms `TopCat.Sheaf.pullbackCompIsoOfEq` between pullbacks along maps equal to the
inclusion `W_IK → X_K^reg`. -/
private theorem trans_pullbackCompIsoOfEq_regLocus_K
    (F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus K))) :
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp (hIJ.trans hJK))).hom.app F ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))
        rfl).inv.app F ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (TopCat.ofHom_inclusion_comp_ofHom_subtypeVal
              (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK))).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))
        rfl).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))).obj F) =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (TopCat.ofHom_inclusion_comp_ofHom_subtypeVal
          (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK))).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet K)))).obj F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
        (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp hJK)).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion hJK))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK))) rfl).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK).symm).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))).obj F) := by
  have hι := TopCat.ofHom_inclusion_comp_ofHom_subtypeVal
    (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
  have p₁ := 𝒜.trans_p₁ hIJ hJK
  rw [← cancel_mono ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) p₁).hom.app _)]
  simp only [Category.assoc]
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp (w := hι) (w' := rfl)]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app,
    Category.comp_id]
  have w₄ := 𝒜.trans_w₄ hIJ hJK
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp (w := rfl) (w' := w₄)]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (e := TopCat.ofHom_inclusion_comp_ofHom_subtypeVal _)
      (e' := 𝒜.ofHom_subtypeVal_regZeroSetSlice_comp (hIJ.trans hJK)),
    Iso.inv_hom_id_app_assoc]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: for a sheaf `F` on
`X_J^reg`, the two identifications of pullbacks of `F` to `W_IK` that the composition law produces,
one through `C_IK` and `C_IJ` and one through `W_JK`, `Z_J` and `W_IJ`, agree. Both are composites
of the canonical isomorphisms `TopCat.Sheaf.pullbackCompIsoOfEq` between pullbacks along maps
equal to `W_IK → X_J^reg`. -/
private theorem trans_pullbackCompIsoOfEq_regLocus_J
    (F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus J))) :
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))
        rfl).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint hJK))).obj
          F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom
              (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))
            (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hJK)) rfl).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal hIJ hJK)).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) rfl).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))).obj F) =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK).symm).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint hJK))).obj
          F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
        (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion hJK))
            (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hJK)) rfl).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_regZeroSetSliceFootprint_comp hJK)).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom
          (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
        (g := TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK)) rfl).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))).obj F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))).obj F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp hIJ)).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion hIJ))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ))) rfl).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion hIJ hJK)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))).obj F) := by
  have w₁ := 𝒜.trans_w₁ hIJ hJK
  have w₂ := 𝒜.trans_w₂ hIJ hJK
  rw [← cancel_mono ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
    (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
      TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))
    (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ))) rfl).hom.app _)]
  simp only [Category.assoc]
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (w := 𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal hIJ hJK) (w' := w₁),
    ← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp (w := rfl) (w' := w₂)]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hm₁ := (Category.assoc _ _ _).trans w₁
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp (e := rfl) (e' := hm₁),
    Iso.inv_hom_id_app_assoc]
  have hm₂ := 𝒜.trans_hm₂ hIJ hJK
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (e := (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm) (e' := hm₂),
    Iso.inv_hom_id_app_assoc]
  have w₃ := 𝒜.trans_w₃ hIJ hJK
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
    (w := 𝒜.ofHom_regZeroSetSliceFootprint_comp hJK) (w' := w₃)]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (e := (𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK).symm) (e' := hm₁),
    Iso.inv_hom_id_app_assoc]

/-- A step of `regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux`: for a sheaf `F` on
`X_I^reg`, the two identifications of pullbacks of `F` to `W_IK` that the composition law produces,
one through `C_IK` and `C_IJ` and one through `W_IJ` and `Z_I`, agree. Both are composites of the
canonical isomorphisms `TopCat.Sheaf.pullbackCompIsoOfEq` between pullbacks along maps equal to
`W_IK → X_I^reg`. -/
private theorem trans_pullbackCompIsoOfEq_regLocus_I
    (F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))) :
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK)) rfl).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ))).obj
          F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_regLocusSliceFootprintRestrict_comp hIJ hJK)).hom.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)))
        (g := TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK))) rfl).hom.app F ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceFootprint_comp (hIJ.trans hJK))).inv.app F =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion hIJ hJK)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ))).obj
          F) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (𝒜.regZeroSetSliceInclusion hIJ))
            (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ)) rfl).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_regZeroSetSliceFootprint_comp hIJ)).inv.app F) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).obj F) := by
  have hm := 𝒜.trans_hm hIJ hJK
  rw [← cancel_mono ((TopCat.Sheaf.pullbackCompIsoOfEq _
    (𝒜.ofHom_regZeroSetSliceFootprint_comp (hIJ.trans hJK))).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp (e := rfl) (e' := hm)]
  have hw := 𝒜.trans_hw hIJ hJK
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (w := 𝒜.ofHom_regZeroSetSliceFootprint_comp hIJ)
      (w' := hw), Functor.map_comp_assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id,
    Iso.inv_hom_id_app_assoc]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp
      (e := 𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion hIJ hJK)
      (e' := hm), Iso.inv_hom_id_app_assoc]

/-- The composition law of `regZeroSetSliceNormalOrientationIso_trans_hom_eq`, for any natural
transformation `η` into `Hom(Λ₁ ⊗ Λ₂, -)` in place of the precomposition with the splitting
followed by the twist by the cross identification: if the slice comparison on `C_IK` is `η`, then
the currying, then the composite of the comparisons on `C_JK` and `C_IJ`, then so is the slice
comparison on `W_IK`, with the comparisons on `W_JK` and `W_IJ`. Stating it for a variable `η`
keeps its composite with the currying well typed without unfolding. -/
private theorem regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux
    (η : ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ I)) → E α))) ⟶
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α)) ⊗
        ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α)))) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let ι := ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
    let g := 𝒜.regLocusSliceFootprintRestrict hIJ hJK
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oJ := orientationSheaf k (𝒜.regLocus J)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
    let oI := orientationSheaf k (𝒜.regLocus I)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
    let j := ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)
    let q := 𝒜.regZeroSetSliceFootprintRestrict hIJ hJK
    (𝒜.regLocusSliceNormalOrientationIso k (hIJ.trans hJK)).hom =
      (sheafCompose_map _ η).app oC ≫ (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app oC ≫
        (sheafCompose _ (ihom Λ₂)).map
          ((sheafCompose _ (ihom Λ₁)).map
              ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ι)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))
                (h := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))
                (TopCat.ofHom_inclusion_comp_ofHom_subtypeVal _)).inv.app oK) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ι)).inv.app
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))).obj oK) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ι)).map
              (𝒜.regLocusSliceNormalOrientationIso k hJK).hom ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ι)
              (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hJK)) rfl).hom.app oJ ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
              (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))
              (h := TopCat.ofHom ι ≫ TopCat.ofHom (𝒜.regLocusSliceFootprint hJK))
              (𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal hIJ hJK)).inv.app oJ) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom g)).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))).obj oJ) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
          (𝒜.regLocusSliceNormalOrientationIso k hIJ).hom ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
          (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ))
          (h := TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK)))
          (𝒜.ofHom_regLocusSliceFootprintRestrict_comp hIJ hJK)).hom.app oI →
        (𝒜.regZeroSetSliceNormalOrientationIso k (hIJ.trans hJK)).hom =
        (sheafCompose_map _ η).app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))).obj
              (𝒜.regZeroSetOrientationSheaf k K)) ≫
          (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))).obj
              (𝒜.regZeroSetOrientationSheaf k K)) ≫
          (sheafCompose _ (ihom Λ₂)).map
            ((sheafCompose _ (ihom Λ₁)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                  (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
                  (h := TopCat.ofHom
                    (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
                  (TopCat.ofHom_inclusion_comp_ofHom_subtypeVal _)).inv.app
                    (𝒜.regZeroSetOrientationSheaf k K)) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom j)).inv.app
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))).obj
                    (𝒜.regZeroSetOrientationSheaf k K)) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
                (𝒜.regZeroSetSliceNormalOrientationIso k hJK).hom ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK)) rfl).hom.app
                  (𝒜.regZeroSetOrientationSheaf k J) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom q)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
                (h := TopCat.ofHom j ≫ TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK))
                (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm).inv.app
                  (𝒜.regZeroSetOrientationSheaf k J)) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom q)).inv.app
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))).obj
                (𝒜.regZeroSetOrientationSheaf k J)) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom q)).map
            (𝒜.regZeroSetSliceNormalOrientationIso k hIJ).hom ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom q)
            (g := TopCat.ofHom (𝒜.regZeroSetSliceFootprint hIJ))
            (h := TopCat.ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
            (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK)).hom.app
              (𝒜.regZeroSetOrientationSheaf k I) := by
  dsimp only
  intro eC
  simp only [regZeroSetSliceNormalOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom]
  rw [eC]
  simp only [Functor.map_comp, Category.assoc]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app_assoc,
    ← Functor.map_comp_assoc]
  dsimp only [Functor.comp_obj]
  rw [(sheafCompose_map _ _).naturality_assoc,
    Sheaf.sheafComposeIhomTensorIso_hom_naturality_assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  simp only [Functor.map_comp, Category.assoc]
  repeat rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  dsimp only [regZeroSetOrientationSheaf, Functor.comp_obj]
  simp only [Functor.map_comp, Category.assoc]
  repeat rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  -- the twist by `k ⊗ o(E_(J∖I))` moved past the pullbacks along the two sides of the square
  -- `W_IK → C_IK → C_IJ`, `W_IK → W_IJ → C_IJ`
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_assoc _ rfl,
    TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_assoc _
      (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion hIJ hJK),
    ← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
    ← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 1
  · congr 1
    simp only [Functor.map_comp, Category.assoc]
    repeat rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_assoc _ rfl,
      TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_assoc _
        (𝒜.ofHom_regZeroSetSliceInclusion_comp_inclusion hIJ hJK).symm,
      ← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
      ← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
    simp only [← Functor.map_comp_assoc]
    congr 1
    · -- the identifications of pullbacks of `o_(X_K^reg)`
      congr 1
      exact 𝒜.trans_pullbackCompIsoOfEq_regLocus_K hIJ hJK k _
    congr 2
    -- the identifications of pullbacks of `o_(X_J^reg)`
    exact 𝒜.trans_pullbackCompIsoOfEq_regLocus_J hIJ hJK k _
  congr 2
  -- the identifications of pullbacks of `o_(X_I^reg)`
  exact 𝒜.trans_pullbackCompIsoOfEq_regLocus_I hIJ hJK k _

/-- **The composition law of the slice comparison on `W_IK`.** Let `I ⊆ J ⊆ K`, `W = W_IK`,
`j : W → W_JK` the inclusion, `q : W → W_IJ` the restriction `regZeroSetSliceFootprintRestrict`
of the footprint map `ψ_JK`, `Λ₁ = k ⊗ o(E_(K ∖ J))`, `Λ₂ = k ⊗ o(E_(J ∖ I))`, and `𝓕_I` the
restriction `regZeroSetOrientationSheaf` of the orientation sheaf of `X_I^reg` to the regular zero
set `Z_I`. The forward map of the slice comparison `Φ^W_IK` on `W` is the composite of

* the precomposition with the inverse of the identification `k ⊗ o(E_(K ∖ I)) ≅ k ⊗ o(E_(K ∖ J) ×
  E_(J ∖ I))` along `LinearEquiv.piFinsetSdiffSdiff`, then the twist by
  `baseChangeOrientationModuleCrossEquiv` and the currying `sheafComposeIhomTensorIso`;
* inside the twist by `Λ₂`: the identification of the pullbacks of `𝓕_K` to `W` along the
  inclusion and along `j` then the inclusion of `W_JK`, inside the twist by `Λ₁`, the twist by
  `Λ₁` moved past `j^*`, `j^*` of the slice comparison `Φ^W_JK`, and the identification
  `j^* ψ_JK^* ≅ q^* (W_IJ → Z_J)^*`;
* the twist by `Λ₂` moved past `q^*`, `q^*` of the slice comparison `Φ^W_IJ`, and the
  identification `q^* ψ_IJ^* ≅ ψ_IK^*` of pullbacks of `𝓕_I` given by the cocycle
  `ψ_IJ ∘ q = ψ_IK`. -/
theorem regZeroSetSliceNormalOrientationIso_trans_hom_eq :
    let j := ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)
    let q := 𝒜.regZeroSetSliceFootprintRestrict hIJ hJK
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oW := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))).obj
        (𝒜.regZeroSetOrientationSheaf k K)
    (𝒜.regZeroSetSliceNormalOrientationIso k (hIJ.trans hJK)).hom =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app oW ≫
        (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app oW ≫
        (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app oW ≫
        (sheafCompose _ (ihom Λ₂)).map
          ((sheafCompose _ (ihom Λ₁)).map
              ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
                (h := TopCat.ofHom
                  (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
                rfl).inv.app (𝒜.regZeroSetOrientationSheaf k K)) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom j)).inv.app
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))).obj
                  (𝒜.regZeroSetOrientationSheaf k K)) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
              (𝒜.regZeroSetSliceNormalOrientationIso k hJK).hom ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
              (g := TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK)) rfl).hom.app
                (𝒜.regZeroSetOrientationSheaf k J) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom q)
              (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
              (h := TopCat.ofHom j ≫ TopCat.ofHom (𝒜.regZeroSetSliceFootprint hJK))
              (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm).inv.app
                (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom q)).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))).obj
              (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom q)).map
          (𝒜.regZeroSetSliceNormalOrientationIso k hIJ).hom ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom q)
          (g := TopCat.ofHom (𝒜.regZeroSetSliceFootprint hIJ))
          (h := TopCat.ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
          (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK)).hom.app
            (𝒜.regZeroSetOrientationSheaf k I) := by
  -- the two statements differ only in how the target of the twist by the cross identification
  -- and the source of the currying are written, which agree by unfolding `ihom` and the monoidal
  -- product of `ModuleCat`
  have hη : ∀ (Y : TopCat.{w}) (F : Y.Sheaf (ModuleCat.{w} k)) {G : Y.Sheaf (ModuleCat.{w} k)}
      (h : (sheafCompose _
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α)) ⊗
          ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))))).obj F ⟶ G),
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app F ≫
        (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app F ≫ h =
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
            ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
              _).symm.toLinearMap) ≫
          (internalHom.mapIso (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op).hom :
          ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ I)) → E α))) ⟶
            ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α)) ⊗
              ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))))).app F ≫ h :=
        fun Y F _ h ↦ by
    rw [sheafComposeMapIso_hom]
    -- the two sides agree by unfolding `sheafCompose_map` of a composite: `sheafCompose_comp`
    -- does not apply, since the target of `pre` and the source of the twist by the cross
    -- identification agree only by unfolding `ihom`
    rfl
  have eC := 𝒜.regLocusSliceNormalOrientationIso_trans_hom_eq hIJ hJK k
  dsimp only at eC
  -- `erw`: for the same reason, `rw` does not see the composite in `eC`
  erw [hη] at eC
  have h := 𝒜.regZeroSetSliceNormalOrientationIso_trans_hom_eq_aux hIJ hJK k _ eC
  dsimp only at h ⊢
  rw [h, sheafComposeMapIso_hom]
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
