/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.InvariantsDualTensor
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceInvariantKSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceSupportCompact

/-!
# The invariants of the twisted local homology of the slice as the virtual orientation sheaf

Test.
-/

public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace SymplecticGeometry Module
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

theorem pullback_regLocusSliceLocalHomology_comp_evaluation {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (𝒜.regLocusSliceLocalHomology k hIJ hJB 0) ⋙
          (evaluation _ _).obj (SingleObj.star _) =
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
          (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))))).obj := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  have := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  let := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice hIJ)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  let Z₁ : Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))) →o Set (𝒜.regLocusSlice hIJ) :=
    (𝒜.deformationSliceZeroSupportHom hIJ hJB).comp
      ⟨Compacts.map Subtype.val continuous_subtypeVal,
        Compacts.map_mono Subtype.val continuous_subtypeVal⟩
  let Z₂ : Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))) →o Set (𝒜.regLocusSlice hIJ) :=
    ⟨fun K ↦ (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K).map
        (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous,
      fun _ _ h ↦ Set.image_mono (Set.preimage_mono h)⟩
  have hZ : Z₁ = Z₂ := OrderHom.ext _ _ (funext fun K ↦
    (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K).symm)
  have hn : 0 = finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) := by
    rw [finrank_ulift, finrank_euclideanSpace_fin, h0]
  have e₁ : (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (𝒜.regLocusSliceLocalHomology k hIJ hJB 0) ⋙
          (evaluation _ _).obj (SingleObj.star _) =
      Z₁.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ) 0 :=
    rfl
  have e₂ : (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
          (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))))).obj =
      Z₂.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
        (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))) :=
    by rw [KSheaf.pullback_obj_obj, TauCeti.orientationKSheaf_obj]; rfl
  have hc : Z₁.monotone.functor.op ⋙
        localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ) 0 =
      Z₂.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
        (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))) := by
    rw [hZ, ← hn]
  exact e₁.trans (hc.trans e₂.symm)

/-- test -/
noncomputable def regLocusSliceLocalHomologyOrientationIso {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (𝒜.regLocusSliceLocalHomology k hIJ hJB 0) ⋙
        (evaluation _ _).obj (SingleObj.star _) ⋙ 𝕆ₑ[k, E] I ≅
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
              (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice hIJ)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  Functor.isoWhiskerRight (eqToIso (𝒜.pullback_regLocusSliceLocalHomology_comp_evaluation k hIJ
    hJB h0)) (𝕆ₑ[k, E] I)

theorem regLocusSliceLocalHomologyOrientationIso_hom_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ) :
    (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0).hom.app K =
      (𝕆ₑ[k, E] I).map (eqToHom (Functor.congr_obj
        (𝒜.pullback_regLocusSliceLocalHomology_comp_evaluation k hIJ hJB h0) K)) := by
  rw [regLocusSliceLocalHomologyOrientationIso, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, eqToIso.hom, eqToHom_app]

/-- A step of `regLocusSliceLocalHomologyOrientationIso_hom_comm`: an endomorphism `a` of
`P = Hₙ(Y, Y ∖ S; k)` induced by `f`, read on `Hom(L, -)` and followed by precomposition with `τ`,
agrees with the map that `f` induces on `Hom(L, Hₙ'(Y, Y ∖ S'; k))` through the identifications
along `S = S'` and `n = n'`. -/
private theorem ihom_map_localHomologyMap_comp_pre_comp_eqToHom {Y : Type w}
    [TopologicalSpace Y] {L : ModuleCat.{w} k} (τ : L ⟶ L) {f f' : C(Y, Y)} (hf : f = f')
    {S S' : Set Y} {n n' : ℕ} (hS : S = S') (hn : n = n') (h : f ⁻¹' S ⊆ S) (h' : f' ⁻¹' S' ⊆ S')
    {P : ModuleCat.{w} k} (a : P ⟶ P) (hP : P = localHomology (ModuleCat.of k k) S n)
    (ha : a = eqToHom hP ≫ localHomologyMap (ModuleCat.of k k) f h n ≫ eqToHom hP.symm)
    {Q R₁ R₂ : ModuleCat.{w} k} (p₁ : (ihom L).obj P = Q)
    (p₂ : Q = (ihom L).obj (localHomology (ModuleCat.of k k) S' n'))
    (q₁ : (ihom L).obj P = R₁) (q₂ : R₁ = R₂)
    (q₃ : R₂ = (ihom L).obj (localHomology (ModuleCat.of k k) S' n')) :
    (ihom L).map a ≫ (MonoidalClosed.pre τ).app P ≫ eqToHom p₁ ≫ eqToHom p₂ =
      eqToHom q₁ ≫ eqToHom q₂ ≫ eqToHom q₃ ≫
        (ihom L).map (localHomologyMap (ModuleCat.of k k) f' h' n') ≫
          (MonoidalClosed.pre τ).app _ := by
  subst hf hP ha hS hn q₂ p₂ q₃
  simp

theorem regLocusSliceLocalHomologyOrientationIso_hom_comm {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    Functor.whiskerLeft ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓
        𝒜.footprintOpens J : Opens (TopCat.of X)).subtypeVal)).obj
          (𝒜.regLocusSliceLocalHomology k hIJ hJB 0))
        (ModuleCat.ihomConjAction
          (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
            (Finset.restrict₂MonoidHom Γ hIJ)) g) ≫
        (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0).hom =
      (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0).hom ≫
        𝒜.regZeroSetOverlapSliceKAction k hIJ h0 g := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  have := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  let := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice hIJ)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ext ⟨K⟩ : 2
  have hK := 𝒜.regZeroSetOverlapSliceKAction_app_comp k hIJ h0 g K
  refine (cancel_mono (eqToHom (KSheaf.compose_obj_obj_obj 𝕆ₑ[k, E] I
      ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
        (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
            (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))
      (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K))) ≫
    (𝕆ₑ[k, E] I).map
      (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap hIJ) _ _) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
            (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K).map
              (𝒜.regZeroSetOverlapSliceMap hIJ)
              (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (𝒜.regLocusSlice hIJ)
            (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))))).1 ?_
  erw [NatTrans.comp_app, NatTrans.comp_app]
  rw [Category.assoc, Category.assoc, hK]
  rw [regLocusSliceLocalHomologyOrientationIso_hom_app, Functor.whiskerLeft_app,
    ModuleCat.ihomConjAction_app]
  simp only [eqToHom_map, eqToHom_trans, Category.assoc]

  have hS := (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K).symm
  have hn : 0 = finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) := by
    rw [finrank_ulift, finrank_euclideanSpace_fin, h0]
  simp only [restrictAction_def]
  refine ihom_map_localHomologyMap_comp_pre_comp_eqToHom k _ rfl (n := 0) hS ?_
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g
      (K.map Subtype.val continuous_subtypeVal)) _ _ rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm _ _ _ _ _
  rw [finrank_ulift, finrank_euclideanSpace_fin, h0]

/-- test he -/
theorem ImplicitAtlas.mapHom_restrict₂_comp_partialVirtualCoefficients_map {I J : Finset A} (hIJ : I ⊆ J)
    (g : (α : J) → Γ α) :
    (SingleObj.mapHom _ _ (Finset.restrict₂MonoidHom Γ hIJ) ⋙
        ImplicitAtlas.partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
        (Iso.refl _).hom =
      (Iso.refl _).hom ≫ ModuleCat.ofHom (Representation.dual
        (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ hIJ)) g) := by
  ext φ : 2
  simp [Representation.dual_apply, Representation.dualOrientationLine_map]
  -- `ModuleCat.hom_ofHom` does not fire: the module of the left side is the value of the action,
  -- which is the dual of `k ⊗ o(E_I)` only by definition (`Representation.dualOrientationLine_obj`)
  rfl

/-- test main -/
noncomputable def regLocusSliceTwistedLocalHomologyLimIso {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB 0 ⋙ lim) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice hIJ)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceLocalHomology k hIJ hJB 0)).limTensorDualIsoFixedSubfunctor
      (ImplicitAtlas.mapHom_restrict₂_comp_partialVirtualCoefficients_map k hIJ) ≪≫
    Functor.fixedSubfunctorIso (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0)
      (𝒜.regLocusSliceLocalHomologyOrientationIso_hom_comm k hIJ hJB h0) ≪≫
    (𝒜.regZeroSetOverlapSliceInvariantKIso k hIJ h0).symm

theorem regLocusSliceTwistedLocalHomologyLimIso_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceTwistedLocalHomologyLimIso k hIJ hJB h0 =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
      haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
      letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
        (𝒜.regLocusSlice hIJ)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice hIJ)
      ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
            Opens (TopCat.of X)).subtypeVal)).obj
            (𝒜.regLocusSliceLocalHomology k hIJ hJB 0)).limTensorDualIsoFixedSubfunctor
          (ImplicitAtlas.mapHom_restrict₂_comp_partialVirtualCoefficients_map k hIJ) ≪≫
        Functor.fixedSubfunctorIso (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0)
          (𝒜.regLocusSliceLocalHomologyOrientationIso_hom_comm k hIJ hJB h0) ≪≫
        (𝒜.regZeroSetOverlapSliceInvariantKIso k hIJ h0).symm :=
  (rfl)

/-- sections -/
theorem coe_regZeroSetOverlapSliceInvariantKIso_hom_app_regLocusSliceTwistedLocalHomologyLimIso
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ)
    (x : ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB 0 ⋙ lim)).obj K) :
    ((𝒜.regZeroSetOverlapSliceInvariantKIso k hIJ h0).hom.app K
        ((𝒜.regLocusSliceTwistedLocalHomologyLimIso k hIJ hJB h0).hom.app K x)).val =
      (𝒜.regLocusSliceLocalHomologyOrientationIso k hIJ hJB h0).hom.app K
        (ModuleCat.ofHom (dualTensorHom k (k ⊗[ℤ] orientationModule ((α : I) → E α))
          (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (𝒜.deformationSliceZeroSupportHom hIJ hJB
            (K.unop.map Subtype.val continuous_subtypeVal)) 0) (TensorProduct.comm _ _ _
          (limit.π (((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓
            𝒜.footprintOpens J : Opens (TopCat.of X)).subtypeVal)).obj
              (𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB 0)).obj K)
            (SingleObj.star _) x)))) := by
  rw [regLocusSliceTwistedLocalHomologyLimIso_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  simp only [NatTrans.comp_app]
  erw [Iso.inv_hom_id_app_apply, Functor.coe_fixedSubfunctorIso_hom_app_apply]
  congr 1
  refine ModuleCat.hom_ext ?_
  erw [Functor.limTensorDualIsoFixedSubfunctor_hom_app_apply]
  rw [Iso.refl_hom]
  -- `erw`: the identity is that of the value of the action, the dual of `k ⊗ o(E_I)` only by
  -- definition
  erw [ModuleCat.hom_id, LinearMap.lTensor_id]
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
