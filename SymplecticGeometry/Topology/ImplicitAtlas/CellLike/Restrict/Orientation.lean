/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Footprint

/-!
# The footprint compatibility of the restricted orientation data, moved to `σ`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, `o` orientation data of `σ` over `k` (`CellLikeStratification.Orientation`), `s` a stratum,
`t ≤ s` and `I ⊆ J`. The field `normalIso_footprintMap` of orientation data, written for the data
`o.restrictNormalIso s _ t` of the restricted stratification `σ.restrictCellLikeStratification s`
of `σ.restrictAtlas s`, compares two morphisms on the slice `C' = Y'_J ↓∩ C'_IJ` of the closed
strata of `t` of the restricted atlas. This file moves its right side to `σ`, and reduces the
field to an equation of `σ`:

* `pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_restrictNormalIso_hom`:
  that right side, pushed forward along `restrictRegStratumSliceHomeomorph h s t` and followed
  by the base change isomorphism of the square of the footprint maps and by
  `restrictRegStratumIicOrientationSheafIso k I s t`, is a composite
  in which the restricted data no longer appear: the swap of the twists moved past the
  pushforward, the slice comparison `σ.regStratumSliceNormalOrientationIso k h s` pulled back to
  `Y_J^t ↓∩ C_IJ`, and the pullback along the footprint map `Y_J^t ↓∩ C_IJ → Y_I^t` of the steps
  of `restrictNormalPushforwardIso s I t` that follow the transport of orientation sheaves:
  the inverse of `o.normalIso I s` pulled back to `Y_I^t`, the currying, the twist by
  `restrictLineBaseChangeIso` and `o.normalIso I t`.

The left side of the field, pushed forward and composed in the same way, is written with `σ` and
`o` by `pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom` of
`CellLike/Orientation.lean`. The proof puts the middle morphism of the field into
`pushforward_map_sheafComposeIhomCompIhomIso_hom_app_comp_restrictNormalIso_hom` (the outer layers)
and rewrites it with
`pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_footprint`
(`CellLike/Restrict/Footprint.lean`).

* `restrictNormalIso_footprintMap_iff`: the field for the restricted data holds at `I ⊆ J` and `t`
  if and only if the two composites of `σ` and `o` given by these two lemmas agree once their
  common first step, the move of a twist past the pushforward, is dropped. Pushforward along a
  homeomorphism is faithful, and the two lemmas compose the pushed-forward sides with the same
  isomorphism, so the restricted equation is equivalent to an equation on `Y_J^t ↓∩ C_IJ` in
  which the restricted orientation data no longer appear.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k) (s : S) {I J : Finset A} (h : I ⊆ J) (t : Iic s)

/-- **The right side of the compatibility of the restricted data with the footprint maps, moved to
`σ`.** For `I ⊆ J` and `t ≤ s`, write `C' = Y'_J ↓∩ C'_IJ` and `C = Y_J^t ↓∩ C_IJ` for the slices
of the closed strata of `t` of the restricted atlas and of `σ`,
`φ_C = restrictRegStratumSliceHomeomorph h s t : C' ≃ₜ C`,
`φ_I = restrictRegStratumIicHomeomorph I s t`, `ψ' : C' → Y'_I` and `ψ : C → Y_I^t` for the
footprint maps, `ι : C → Y_J^s ↓∩ C_IJ` and `ι_I : Y_I^t → Y_I^s` for the inclusions,
`L = k ⊗ (o_t ⊗ o_s^∨)`, `Λ = k ⊗ o(E_(J∖I))` and `F'` for the pullback to `C'` of the
orientation sheaf of the regular locus `R'_J` of `σ.restrictAtlas s`.

The right side of `normalIso_footprintMap` for the restricted data at `I ⊆ J` and `t`, that is the
swap of the twists by `L` and `Λ`, the slice comparison of the restricted atlas restricted to `C'`
and the pullback along `ψ'` of `o.restrictNormalIso s I t`, pushed forward along `φ_C` and followed
by the inverse base change isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` and by `ψ^*` of
`restrictRegStratumIicOrientationSheafIso k I s t`, is the composite of:

* the moves of `Hom(Λ, -)` and of `Hom(L, -)` past `(φ_C)_*`, and the swap at `(φ_C)_* F'`;
* inside the twist by `L`: the move of `Hom(Λ, -)` past `(φ_C)_*`, and the right side of
  `pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_footprint`,
  in which the slice comparison of the restricted atlas is replaced by the pullback along `ι` of
  `σ.regStratumSliceNormalOrientationIso k h s`;
* the move of `Hom(L, -)` past `ψ^*`;
* `ψ^*` of the twist by `L` of the inverse of `ι_I^*` of `o.normalIso I s`, the move of the twist
  by `k ⊗ o_s` past `ι_I^*` and `ι_I^* j_s^* ≅ j_t^*`, followed by the currying
  `Sheaf.sheafComposeIhomTensorIso`, the precomposition with the inverse of
  `o.restrictLineBaseChangeIso s t` and `o.normalIso I t`. -/
theorem pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_restrictNormalIso_hom :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
            (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                        (σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app
                    _).hom ≫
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
                    ((σ.restrictCellLikeStratification
                      s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
                  (g := ofHom (ContinuousMap.subtypeVal
                    ((σ.restrictCellLikeStratification s).regStratumIic I t)))
                  (by
                    ext x : 1
                    exact (σ.restrictAtlas s).coe_regLocusSliceInterFootprint_apply h _ x)).app
                  _).inv) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
              ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint
              h ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).map
            (o.restrictNormalIso s I t).hom) ≫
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
            t).symm)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        _).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                (σ.restrictAtlas s).regLocusSlice h)))).obj
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t)))).obj
              (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J)))))).inv ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
          (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.pushforwardSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
            _).hom ≫
          (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                        (σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app
                    _).hom ≫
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
                (f := ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
                (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
                  (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                    (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
                (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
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
              (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h s t)).app _).inv) ≫
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map
                (o.normalIso I s).inv ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (ContinuousMap.inclusion
                  (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).hom.app
                _ ≫
              (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
                ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (ContinuousMap.inclusion
                    (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                  (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
                  (by ext; rfl)).hom.app _)) ≫
          (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
            (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
          (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
          (o.normalIso I t).hom) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  -- the outer layers, with the middle morphism of the field as `N`
  rw [o.pushforward_map_sheafComposeIhomCompIhomIso_hom_app_comp_restrictNormalIso_hom s h t,
    restrictNormalPushforwardIso_hom]
  -- the moves of the twist by `L` past `(φ_I)_*` and the transports of `Y'_I` cancel
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ ?_))
  -- the middle morphism, with the first steps of `restrictNormalPushforwardIso s I t` moved
  -- inside the twist by `L`, by the comparison on the closed stratum of `s`
  have hN := (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).congr_map
    (σ.pushforward_map_pullback_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_footprint
      k h s t)
  simp only [Functor.map_comp, Category.assoc] at hN ⊢
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc, reassoc_of% hN]
  -- the two sides differ only in how the sheaf `F'` is written
  simp only [Functor.comp_obj]

/-- **The compatibility of the restricted data with the footprint maps, as an equation of `σ`.**
For `I ⊆ J` and `t ≤ s`, with `C'`, `C`, `φ_C` as in
`pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom`, the equation of
`normalIso_footprintMap` for the restricted data at `I ⊆ J` and `t` (the stratification
`σ.restrictCellLikeStratification s` of `σ.restrictAtlas s`, with the line `o.restrictLine s t`
and the isomorphisms `o.restrictNormalIso s _ t`), an equation of morphisms of sheaves on `C'`,
holds if and only if an equation of morphisms of sheaves on `C` holds: its two sides are the
right sides of `pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom`
and of `pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_restrictNormalIso_hom`
without their common first step, the move of `Hom(Λ, -)` past `(φ_C)_*` for
`Λ = k ⊗ o(E_(J∖I))`. In that equation the restricted orientation data no longer appear: only
`σ`, the isomorphisms `o.normalIso _ s`, `o.normalIso I t`, `o.restrictNormalPushforwardIso s J t`
and the comparisons of the restriction with `σ`.

The pushforward along the homeomorphism `φ_C` is faithful, and those two lemmas compose the two
sides of the restricted equation, pushed forward along `φ_C`, with the same isomorphism. -/
theorem restrictNormalIso_footprintMap_iff :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).inv.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).map
              (o.restrictNormalIso s J t).hom) ≫
          ((σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t).hom) =
      ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
            (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                        (σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app
                    _).hom ≫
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
                    ((σ.restrictCellLikeStratification
                      s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
                  (g := ofHom (ContinuousMap.subtypeVal
                    ((σ.restrictCellLikeStratification s).regStratumIic I t)))
                  (by
                    ext x : 1
                    exact (σ.restrictAtlas s).coe_regLocusSliceInterFootprint_apply h _ x)).app
                  _).inv) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
              ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint
              h ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).map
            (o.restrictNormalIso s I t).hom) ↔
    (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
            ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).inv.app _) ≫
          (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
            (f' := ofHom (ContinuousMap.subtypeVal
              ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                (σ.restrictAtlas s).regLocusSlice h)))
            (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
            (congrArg ofHom
              (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
            ((o.restrictNormalPushforwardIso s J t).hom ≫
              (σ.restrictRegStratumIicOrientationSheafIso k J s t).hom)) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom =
    (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                (σ.restrictAtlas s).regLocusSlice h)))).obj
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t)))).obj
              (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J)))))).inv ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
          (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.pushforwardSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
            _).hom ≫
          (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                        (σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app
                    _).hom ≫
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
                (f := ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
                (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
                  (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
                    (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
                (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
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
              (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h s t)).app _).inv) ≫
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map
                (o.normalIso I s).inv ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (ContinuousMap.inclusion
                  (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).hom.app
                _ ≫
              (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
                ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (ContinuousMap.inclusion
                    (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                  (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
                  (by ext; rfl)).hom.app _)) ≫
          (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
            (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
          (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
          (o.normalIso I t).hom) := by
  -- both lemmas end with the same isomorphism and start with the move of `Hom(Λ, -)` past `(φ_C)_*`
  have hL := o.pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom s h t
  have hR :=
    o.pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_comp_restrictNormalIso_hom s
      h t
  rw [← (Iso.eq_inv_comp _).1 hL, ← (Iso.eq_inv_comp _).1 hR]
  -- `exact`, as the two copies of that move write its source sheaf differently
  exact ((Functor.map_injective _).eq_iff.symm.trans (cancel_mono _).symm).trans (cancel_epi _).symm

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
