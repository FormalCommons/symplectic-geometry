/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationSheafTrans

/-!
# The virtual orientation sheaf

-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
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

variable (k : Type w) [CommRing k]

@[reassoc, elementwise]
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK))) :
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k K)) z).hom ≫
      (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) z).inv =
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k K))
        (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hJK).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hJK))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J))
        (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj (𝒜.regZeroSetOrientationSheaf k J))))
        ((TopCat.comp_app _ _ z).symm.trans ((ConcreteCategory.congr_hom
          (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK) z).trans
          (TopCat.comp_app _ _ z)))) ≫
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J))
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hIJ).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hIJ))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I))
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj (𝒜.regZeroSetOrientationSheaf k I))))
        ((TopCat.comp_app _ _ z).symm.trans (ConcreteCategory.congr_hom
          (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK) z))) := by
  rw [𝒜.regZeroSetSliceOrientationIso_trans_hom_eq hIJ hJK k]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  erw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  have L := Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
    (ofHom (𝒜.regZeroSetSliceFootprint hJK)) (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ))) rfl
    (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k J)) z
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at L
  simp only [← Category.assoc] at L
  rw [Iso.comp_inv_eq] at L
  simp only [Category.assoc] at L
  rw [Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq,
    Sheaf.stalkPullbackIso_inv_naturality_assoc, reassoc_of% L]
  simp only [Iso.hom_inv_id_assoc]
  exact (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _)

theorem chartOrientationSheafIso_trans {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (hUK : (U : Set X) ⊆ 𝒜.footprint K) :
    𝒜.chartOrientationSheafRestrictIso k (hIJ.trans hJK) U hUI hUK =
      𝒜.chartOrientationSheafRestrictIso k hIJ U hUI hUJ ≪≫
        𝒜.chartOrientationSheafRestrictIso k hJK U hUJ hUK := by
  ext D : 4
  induction D using Opposite.rec with | op D => ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (U.sheafRestrict_obj_obj_obj'
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint K)))).obj
      (𝒜.chartOrientationSheaf k K)) D))).1
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (Sheaf.pushforward_obj_obj_obj
    (ofHom (ContinuousMap.subtypeVal (𝒜.footprint K))) (𝒜.chartOrientationSheaf k K)
    (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))).1
  apply (ConcreteCategory.bijective_of_isIso
    ((eqToHom (𝒜.chartOrientationSheaf_def k K)).hom.app _)).1
  apply ((𝒜.regZeroSetOrientationEquivariantStructure k K).invariantPushforwardObjEquiv
    (ofHom (𝒜.regZeroSetFootprint K)) (𝒜.regZeroSetFootprint_restrictAction K) _).injective
  apply Subtype.ext
  refine TopCat.Presheaf.section_ext _ _ _ _ fun y hy ↦ ?_
  have hyU : (𝒜.regZeroSetFootprint K y : X) ∈ U := by
    obtain ⟨a, -, ha⟩ := hy
    exact (congrArg (· ∈ U) ha).mp a.property
  have hIK : y ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK) :=
    (𝒜.mem_regZeroSetSlice_iff_footprint_mem _ y).2 (hUI hyU)
  have hJK' : y ∈ 𝒜.regZeroSetSlice hJK := (𝒜.mem_regZeroSetSlice_iff_footprint_mem _ y).2 (hUJ hyU)
  let z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)) := ⟨y, hIK⟩
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k K)) z).hom).1
  apply (ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor _ z).map
    ((sheafToPresheaf _ _).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom))).1
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k I)) z).inv).1
  symm
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom_apply k hIJ hJK z]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    hJK U hUJ hUK D _ (ofHom (ContinuousMap.inclusion
      (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z) hy]
  erw [Iso.hom_inv_id_apply, Presheaf.germ_comp_eqToHom_stalk_apply]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    hIJ U hUI hUJ D s (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z) _]
  erw [Iso.hom_inv_id_apply, Presheaf.germ_comp_eqToHom_stalk_apply]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    (hIJ.trans hJK) U hUI hUK D s z hy]
  erw [Iso.hom_inv_id_apply]
  all_goals first
    | rfl
    | exact ConcreteCategory.congr_hom (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK) z
    | exact (𝒜.coe_regZeroSetSliceFootprintRestrict_apply hIJ hJK z).symm

end TauCeti.ImplicitAtlasWithBoundary

end
