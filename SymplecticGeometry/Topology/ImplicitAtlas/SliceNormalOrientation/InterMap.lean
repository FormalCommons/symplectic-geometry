/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The restricted slice comparison along maps of the sets

Let `𝒜` be an implicit atlas with boundary, `I ⊆ J` finite, and `C` the slice of `X_J^reg` over
`X_I^reg`. The restricted slice comparison `regLocusSliceInterNormalOrientationIso` is defined
for a set `Y` of `X_J^reg` and a set `Y'` of `X_I^reg` that the footprint map matches on `C`.
This file compares it for two such pairs `Y₁`, `Y₁'` and `Y₂`, `Y₂'`, along continuous maps
`u : Y₁ → Y₂`, `u' : Y₁' → Y₂'` and `v : Y₁ ↓∩ C → Y₂ ↓∩ C` that commute with the inclusions
into the regular loci and with the footprint maps:

* `pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq`: `v^*` of
  the comparison for `Y₂`, `Y₂'` is the comparison for `Y₁`, `Y₁'`, once the iterated pullbacks
  along `u` and `u'` and the inclusions are identified with the pullbacks along the inclusions of
  `Y₁` and `Y₁'` (`TopCat.Sheaf.pullbackCompIsoOfEq`).

This applies to sets that are equal but not by definition, such as the closed strata of a cell-like
stratification and of the same stratification with its poset changed
(`regStratumIic_comap`), with the homeomorphisms `Homeomorph.setCongr` for `u` and `u'`.

The proof applies `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Prism`) to the identity maps of `C` and of the
regular loci, as the proof of
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/InterRelabel.lean`) applies it to the relabelling; the compatibility on
the whole slice is then the naturality of `TopCat.Sheaf.pullbackIdIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set MonoidalClosed Set.Notation
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- **The restricted slice comparison along maps of the sets.** For `I ⊆ J`, let `C` be the slice
of `X_J^reg` over `X_I^reg`, and `Y₁`, `Y₂` sets of `X_J^reg` and `Y₁'`, `Y₂'` sets of
`X_I^reg` for which `regLocusSliceInterNormalOrientationIso` is defined (`hY₁`, `hY₂`). Let
`u : Y₁ → Y₂` and `u' : Y₁' → Y₂'` be maps over the identities of the regular loci (`hu`, `hu'`),
and `v : Y₁ ↓∩ C → Y₂ ↓∩ C` a map that commutes with `u` and the inclusions `ι₁`, `ι₂` into
`Y₁`, `Y₂` (`sqW`) and with `u'` and the footprint maps `ψ₁`, `ψ₂` (`sqψ`). Two morphisms agree:

* `v^*` of the comparison for `Y₂`, `Y₂'`, then the identification `v^* ψ₂^* ≅ ψ₁^* u'^*` for
  `sqψ`, then `ψ₁^*` of the identification `u'^* j₂'^* ≅ j₁'^*` of the pullbacks along the
  inclusions of `Y₂'` and `Y₁'` in `X_I^reg`;
* the twist moved past `v^*`, then, inside the twist, the identification `v^* ι₂^* ≅ ι₁^* u^*`
  for `sqW` and `ι₁^*` of the identification `u^* j₂^* ≅ j₁^*` of the pullbacks along the
  inclusions of `Y₂` and `Y₁` in `X_J^reg`; then the comparison for `Y₁`, `Y₁'`. -/
theorem pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_pullbackCompIsoOfEq
    {I J : Finset A} (h : I ⊆ J) {Y₁ Y₂ : Set (𝒜.regLocus J)} {Y₁' Y₂' : Set (𝒜.regLocus I)}
    (hY₁ : ∀ y : 𝒜.regLocusSlice h,
      𝒜.regLocusSliceFootprint h y ∈ Y₁' ↔ (y : 𝒜.regLocus J) ∈ Y₁)
    (hY₂ : ∀ y : 𝒜.regLocusSlice h,
      𝒜.regLocusSliceFootprint h y ∈ Y₂' ↔ (y : 𝒜.regLocus J) ∈ Y₂)
    (u : of Y₁ ⟶ of Y₂) (u' : of Y₁' ⟶ of Y₂')
    (v : of (Y₁ ↓∩ 𝒜.regLocusSlice h) ⟶ of (Y₂ ↓∩ 𝒜.regLocusSlice h))
    (hu : u ≫ ofHom (ContinuousMap.subtypeVal Y₂) = ofHom (ContinuousMap.subtypeVal Y₁))
    (hu' : u' ≫ ofHom (ContinuousMap.subtypeVal Y₂') = ofHom (ContinuousMap.subtypeVal Y₁'))
    (sqW : v ≫ ofHom (ContinuousMap.subtypeVal (Y₂ ↓∩ 𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (Y₁ ↓∩ 𝒜.regLocusSlice h)) ≫ u)
    (sqψ : v ≫ ofHom (𝒜.regLocusSliceInterFootprint h hY₂) =
      ofHom (𝒜.regLocusSliceInterFootprint h hY₁) ≫ u') :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) v).map
        (𝒜.regLocusSliceInterNormalOrientationIso k h hY₂).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) sqψ).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y₂'))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceInterFootprint h hY₁))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hu').hom.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J) v).hom.app _ ≫
      (sheafCompose _ 𝕆[k, E](I, J)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) sqW).hom.app
            ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y₂))).obj
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
              (ofHom (ContinuousMap.subtypeVal (Y₁ ↓∩ 𝒜.regLocusSlice h)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hu).hom.app
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))) ≫
      (𝒜.regLocusSliceInterNormalOrientationIso k h hY₁).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  set oJ := orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))
  set oI := orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
  -- the identification along a square with an identity, followed by `pullbackIdIso`, is the
  -- identification of `pullbackCompIsoOfEq`
  have hId {P Q R : TopCat.{w}} {a : P ⟶ R} {b : P ⟶ Q} {c : Q ⟶ R} (sq : a ≫ 𝟙 R = b ≫ c)
      (hb : b ≫ c = a) (F : R.Sheaf (ModuleCat.{w} k)) :
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) sq).inv.app F ≫
          (Sheaf.pullback (ModuleCat.{w} k) a).map
            ((Sheaf.pullbackIdIso (ModuleCat.{w} k) R).hom.app F) =
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hb).hom.app F := by
    rw [Sheaf.pullbackCompIsoOfComm_inv_app, ← Sheaf.pullbackCompIsoOfEq_hom_app_comp_id
      (Category.comp_id a), Category.assoc,
      Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq sq (Category.comp_id a) rfl hb,
      Iso.hom_inv_id_app_assoc]
  -- the same for the square `i ≫ 𝟙 = 𝟙 ≫ i` and the composite of the identity with `i`
  have hId' {P R : TopCat.{w}} (i : P ⟶ R) (sq : 𝟙 P ≫ i = i ≫ 𝟙 R)
      (F : R.Sheaf (ModuleCat.{w} k)) :
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) sq).hom.app F ≫
          (Sheaf.pullback (ModuleCat.{w} k) i).map
            ((Sheaf.pullbackIdIso (ModuleCat.{w} k) R).hom.app F) =
        (Sheaf.pullbackIdIso (ModuleCat.{w} k) P).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k) i).obj F) := by
    have := congrArg Iso.hom
      (Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso sq.symm F)
    rwa [Iso.trans_hom, Sheaf.pullbackCompIsoOfComm_symm_app, Iso.app_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.app_hom] at this
  -- `v` lies over the identity of the slice
  have sqr : v ≫ ofHom (ContinuousMap.preimageValInclusion Y₂ (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.preimageValInclusion Y₁ (𝒜.regLocusSlice h)) ≫ 𝟙 _ := by
    ext y : 1
    refine Subtype.ext ?_
    exact (congrArg Subtype.val (ConcreteCategory.congr_hom sqW y)).trans
      (ConcreteCategory.congr_hom hu _)
  have key := Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id
    (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _).symm
    (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _).symm
    (by rw [Category.comp_id, hu]) sqW sqr (by rw [Category.id_comp, Category.comp_id])
    (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY₂).symm
    (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY₁).symm
    (by rw [Category.comp_id, hu']) sqψ (by rw [Category.id_comp, Category.comp_id])
    _ oJ oJ oI oI ((Sheaf.pullbackIdIso _ _).hom.app oJ) ((Sheaf.pullbackIdIso _ _).hom.app oI)
    (𝒜.regLocusSliceNormalOrientationIso k h).hom (𝒜.regLocusSliceNormalOrientationIso k h).hom 1
    (by
      rw [one_zsmul, hId', ← Sheaf.pullbackCompIsoOfComm_hom_app_assoc, hId',
        Sheaf.pullbackSheafComposeIso_hom_app_id_assoc]
      exact (Sheaf.pullbackIdIso _ _).hom.naturality _)
  rw [one_zsmul, hId _ hu, hId _ hu'] at key
  rw [regLocusSliceInterNormalOrientationIso_hom, regLocusSliceInterNormalOrientationIso_hom]
  exact key

end TauCeti.ImplicitAtlasWithBoundary

end
