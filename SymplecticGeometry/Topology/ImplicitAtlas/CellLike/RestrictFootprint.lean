/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict

/-!
# The slice comparison of the restricted atlas in the footprint compatibility

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, `s` a stratum, `t ≤ s` and `I ⊆ J`. The field `normalIso_footprintMap` of orientation data
(Pardon's Definition 6.1.6, [Pardon2016]) for the restricted stratification
`σ.restrictCellLikeStratification s` applies, on the slice `C' = Y'_J ↓∩ C'_IJ` of the closed
stratum of `t` of the restricted atlas, a morphism built from the slice comparison
`(σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h` pulled back along the inclusion
`C' → C'_IJ` and from identifications of iterated pullbacks along the footprint maps and the
inclusions. This morphism does not involve the lines of the orientation data.

`pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_footprint`
moves it to `σ`: pushed forward along `restrictRegStratumSliceHomeomorph h s t` and followed by
the base change isomorphisms of the squares of homeomorphisms on the footprint side and by
`restrictRegLocusOrientationSheafIso k I s`, it is the pullback along
`Y_J^t ↓∩ C_IJ ⊆ Y_J^s ↓∩ C_IJ` of the comparison of the slice comparisons on the closed stratum
of `s` (`pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom`), ending with
`σ.regStratumSliceNormalOrientationIso k h s`, up to the identifications of the iterated
pullbacks. Its proof pastes the base change squares of the cube between `C'` and the regular
locus of the restricted atlas at `I`
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq`) and applies
`pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

open CategoryTheory Set Topology SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

open _root_.TopCat Set.Notation TensorProduct

/-- **The slice comparison of the restricted atlas inside the footprint compatibility, moved to
`σ`.** For `I ⊆ J` and `t ≤ s`, write `Y'_I`, `Y'_J` for the closed strata of `t` of the
restricted stratification, `C' = Y'_J ↓∩ C'_IJ` for their slice, `i' : C' → Y'_J`,
`ι' : C' → C'_IJ` and `j'_I : Y'_I → R'_I` for the inclusions, `ψ' : C' → Y'_I` and
`ψ'_s : C'_IJ → R'_I` for the footprint maps of the restricted atlas, and on the side of `σ`,
`C = Y_J^t ↓∩ C_IJ`, `ι : C → Y_J^s ↓∩ C_IJ` and `ι_I : Y_I^t → Y_I^s` for the inclusions,
`ψ : C → Y_I^t` and `ψ_s : Y_J^s ↓∩ C_IJ → Y_I^s` for the footprint maps,
`φ_C = restrictRegStratumSliceHomeomorph h s t`, `φ_I = restrictRegStratumIicHomeomorph I s t`,
`φ_s = restrictRegLocusSliceHomeomorph h s` and `Λ = k ⊗ o(E_(J∖I))`.

Let `N'` be the morphism `Hom(Λ, i'^* j'_J^* o_(R'_J)) ⟶ ψ'^* j'_I^* o_(R'_I)` that the field
`normalIso_footprintMap` of orientation data of the restricted stratification applies inside the
twist by its line: the twist by `Λ` of `i'^* j'_J^* ≅ ι'^* (C'_IJ ⊆ R'_J)^*`, the move of the twist
past `ι'^*`, `ι'^*` of the slice comparison `(σ.restrictAtlas s).regLocusSliceNormalOrientationIso
k h`, and `ι'^* ψ'_s^* ≅ ψ'^* j'_I^*`. Then the pushforward of `N'` along `φ_C`, followed by the
inverse base change isomorphisms `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` and `(φ_I)_* j'_I^* ≅ ι_I^* (φ_R)_*`
of the squares of the footprint maps and of the inclusions, and by `ψ^* ι_I^*` of
`restrictRegLocusOrientationSheafIso k I s`, is the pushforward along `φ_C` of the first two steps
of `N'`, followed by the inverse base change isomorphism `(φ_C)_* ι'^* ≅ ι^* (φ_s)_*`
(`ofHom_restrictPreimage_comp_restrictRegLocusSliceHomeomorph`), by `ι^*` of the right side of
`pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom`, which ends with the slice
comparison `σ.regStratumSliceNormalOrientationIso k h s`, and by `ι^* ψ_s^* ≅ ψ^* ι_I^*`. -/
theorem pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_footprint
    {I J : Finset A} (h : I ⊆ J) (s : S) (t : Iic s) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                    (σ.restrictAtlas s).regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom ((ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                    ((σ.restrictAtlas s).regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
                (by rfl)).app _).inv) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (ofHom ((ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                  ((σ.restrictAtlas s).regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.subtypeVal
              ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                ((σ.restrictAtlas s).regLocusSlice h)))).map
            ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom ((ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                  ((σ.restrictAtlas s).regLocusSlice h)))
              (g := ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h)) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
                ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                  h t)))
              (g := ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic I t)))
              (by
                ext x : 1
                exact (σ.restrictAtlas s).coe_regLocusSliceInterFootprint_apply h _ x)).app
              _).inv) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
        (congrArg ofHom
          (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
            t).symm)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
            (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).inv.app
            (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
              (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map
            (σ.restrictRegLocusOrientationSheafIso k I s).hom) =
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                    (σ.restrictAtlas s).regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom ((ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                    ((σ.restrictAtlas s).regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
                (by rfl)).app _).inv) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (ofHom ((ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                  ((σ.restrictAtlas s).regLocusSlice h)))).inv.app _) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (σ.ofHom_restrictPreimage_comp_restrictRegLocusSliceHomeomorph h s t)).inv.app
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
          ((σ.restrictAtlas s).regLocusSliceOrientationSheaf k h)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        ((Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom
          ((σ.restrictAtlas s).regLocusSliceOrientationSheaf k h)).inv ≫
        (sheafCompose _
            (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
            (f' := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
            (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
            (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
              (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
            (Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
              (σ.restrictRegLocusOrientationSheafIso k J s).hom) ≫
        (σ.regStratumSliceNormalOrientationIso k h s).hom) ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
          (g := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))) rfl).app _).hom ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
          (g := ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
          (by
            ext x : 1
            apply Subtype.ext
            simp only [hom_comp, hom_ofHom, ContinuousMap.comp_apply,
              coe_regLocusSliceInterFootprint_apply, ContinuousMap.coe_inclusion,
              Set.coe_inclusion]
            exact (𝒜.coe_regLocusSliceInterFootprint_apply h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) ((ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
                (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) x)).symm)).app _).inv := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  -- the footprint side: the two ways round the cube of base change squares from `C'` to `R'_I`
  have hfoot := Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq
    (ModuleCat.{u} k) (f₂ := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (f₂' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
      ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (σ.ofHom_restrictPreimage_comp_restrictRegLocusSliceHomeomorph h s t)
    (σ.ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph h s)
    (congrArg ofHom
      (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s t).symm)
    (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)
    (by
      ext x : 1
      apply Subtype.ext
      exact (𝒜.coe_regLocusSliceInterFootprint_apply h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) x).trans
        (𝒜.coe_regLocusSliceInterFootprint_apply h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) x)).symm)
    (by
      ext x : 1
      exact (σ.restrictAtlas s).coe_regLocusSliceInterFootprint_apply h _ x)
    (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
      (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I)))
  have h956 :=
    σ.pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom k h s t
  -- Strip the common steps of `N'` on both sides. The morphisms after the twist are written on
  -- the domain of `restrictPreimage` and not on `Y'_J ↓∩ C'_IJ`, the source of `φ_C`; the two are
  -- equal only by unfolding, so `rw [Functor.map_comp]` and `simp` do not split their composites,
  -- and `Functor.map_comp` is applied by unification instead.
  rw [Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ ((eq_whisker ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _)
    (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map_comp _ _) _).trans
    (Category.assoc _ _ _)).symm
  apply whisker_eq
  refine Eq.trans (eq_whisker ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _)
    (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map_comp _ _) _) ?_
  rw [Category.assoc]
  apply whisker_eq
  refine Eq.trans (eq_whisker ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _)
    (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map_comp _ _) _) ?_
  rw [Category.assoc]
  conv_lhs => simp only [Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
  -- the footprint side, by the cube; `erw` for the same reason as above
  erw [reassoc_of% hfoot]
  -- move `restrictRegLocusOrientationSheafIso k I s` past the identifications of pullbacks
  rw [← Sheaf.pullbackCompIsoOfEq_inv_naturality,
    ← Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  -- the slice comparison, by the comparison on the closed stratum of `t`
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (eq_whisker h956 _)
  -- what is left are reassociations, through `erw` for the same reason, and the two sides then
  -- differ only in how the spaces of the composites are written
  symm
  erw [Category.assoc, Category.assoc]
  simp only [Functor.map_comp, Iso.app_hom, Iso.app_inv]
  erw [Category.assoc]
  rfl

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
