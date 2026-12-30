/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Footprint
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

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

The right side of that equation still holds the slice comparison of `σ` at `s`, pulled back to
`Y_J^t ↓∩ C_IJ`, followed through the square of footprint maps by the inverse of `o.normalIso I s`
pulled back to `Y_I^t`. The next lemmas rewrite this pair with the field
`normalIso_footprintMap` at `s`:

* `pullback_map_regStratumSliceNormalOrientationIso_comp_pullback_map_normalIso_inv`: the field at
  `s`, solved for the slice comparison and pulled back along the inclusion
  `Y_J^t ↓∩ C_IJ → Y_J^s ↓∩ C_IJ`, with the swap of the twists moved past that pullback by
  `TopCat.Sheaf.pullback_map_sheafCompose_map_comp_sheafComposeIhomCompIhomIso_hom_app_comp_map`;
* `pullback_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv`: the same, with the
  inverse of `o.normalIso I s` pulled back along the footprint map `Y_J^t ↓∩ C_IJ → Y_I^t` and the
  inclusion `Y_I^t → Y_I^s`, as in the right side of `restrictNormalIso_footprintMap_iff`;
* `sheafCompose_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv`: the end of that
  right side, with its grouping and the spelling of its objects, so that `rw` applies to it, and
  its first steps left as variables, with
  `ψ^*` of the inverse of `o.normalIso I s` moved inside the twist by `k ⊗ o.restrictLine s t`
  (`Sheaf.pullbackSheafComposeIso_inv_naturality`) and the pair rewritten by the previous lemma.

On the left side of that equation, `o.normalIso J t` follows the uncurrying of the twists by
`k ⊗ o_s` and `L = k ⊗ (o_t ⊗ o_s^∨)` and the precomposition with the inverse of
`restrictLineBaseChangeIso`, inside the twist by `Λ = k ⊗ o(E_(J∖I))`:

* `normalIso_footprintMap_restrictLine`: the field `o.normalIso_footprintMap h t`, with the twist
  by `k ⊗ o_t` replaced by the twists by `L` and `k ⊗ o_s` through those two steps. The swap of
  `Λ` past `k ⊗ o_t` becomes the swap past `L` followed by the swap past `k ⊗ o_s`
  (`Sheaf.map_sheafComposeIhomTensorIso_hom_app_comp_sheafComposeIhomCompIhomIso`), and the moves
  of the twists past the pullbacks along the inclusion and the footprint map of
  `Y_J^t ↓∩ C_IJ` go through the uncurrying
  (`TopCat.Sheaf.pullback_map_sheafComposeIhomTensorIso_inv_app`).

* `pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom`:
  the left side of the equation of `restrictNormalIso_footprintMap_iff`, with
  `o.restrictNormalPushforwardIso s J t` unfolded and the pullback to `Y_J^t ↓∩ C_IJ` moved
  inside the twist by `L`, rewritten by `normalIso_footprintMap_restrictLine`: `o.normalIso J t`
  and the slice comparison of `σ` at `t` no longer appear in it.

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

omit [Finite S] in
/-- **The compatibility of the orientation data with the footprint maps at `s`, solved for the
slice comparison and pulled back to the closed stratum of `t`.** For `I ⊆ J` and `t ≤ s`, write
`ι : Y_J^t ↓∩ C_IJ → Y_J^s ↓∩ C_IJ` for the inclusion, `ψ_s : Y_J^s ↓∩ C_IJ → Y_I^s` for the
footprint map, `Λ = k ⊗ o(E_(J∖I))` and `L_s = k ⊗ o_s`. The pullback along `ι` of the slice
comparison `σ.regStratumSliceNormalOrientationIso k h s`, followed by the pullback along `ι` of
`ψ_s^*` of the inverse of `o.normalIso I s`, is the composite of:

* the move of `Hom(Λ, -)` past `ι^*`;
* `Hom(Λ, -)` of the pullback along `ι` of the inverse of `o.normalIso J s` restricted to the
  slice, followed by the moves of `Hom(L_s, -)` past the two pullbacks;
* the swap of the twists by `Λ` and `L_s`, at the pullback to `Y_J^t ↓∩ C_IJ`;
* `Hom(L_s, -)` of the move of `Hom(Λ, -)` back inside `ι^*`, followed by the pullback along `ι`
  of the slice comparison `𝒜.regLocusSliceNormalOrientationIso k h` restricted to the stratum of
  `s`, with its pullback isomorphisms;
* the moves of `Hom(L_s, -)` back inside `ι^*` and inside `ψ_s^*`.

That is, `o.normalIso_footprintMap h s` solved for the slice comparison and pulled back along
`ι`, with the swap moved past `ι^*`. -/
@[reassoc]
theorem pullback_map_regStratumSliceNormalOrientationIso_comp_pullback_map_normalIso_inv :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        (σ.regStratumSliceNormalOrientationIso k h s).hom ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map (o.normalIso I s).inv) =
    (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                (o.normalIso J s).inv ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                      (𝒜.regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                    (by rfl)).app _).inv) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom
                  ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))).map
                (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))
                  (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (𝒜.regLocusSliceInterFootprint h
                      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                  (by
                    ext x
                    exact congrArg Subtype.val
                      (𝒜.coe_regLocusSliceInterFootprint_apply h
                        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) x))).app _).inv)) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- `G(β) ≫ R = a ≫ ν` with `β`, `ν` isomorphisms gives `R ≫ ν⁻¹ = G(β⁻¹) ≫ a`; stated for any
  -- category, since `rw` and `simp` do not see through how the field writes the slice
  have solve : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {P W Z V N U : 𝒞} (G : 𝒞 ⥤ 𝒞) (β : P ≅ W)
      (R : G.obj W ⟶ U) (sw : G.obj P ⟶ Z) (m : Z ⟶ V) (q : V ⟶ N) (ν : N ≅ U),
      G.map β.hom ≫ R = sw ≫ m ≫ q ≫ ν.hom → R ≫ ν.inv = (G.map β.inv ≫ sw ≫ m) ≫ q := by
    intro 𝒞 _ P W Z V N U G β R sw m q ν hR
    rw [Iso.comp_inv_eq, ← cancel_epi (G.map β.hom), hR]
    simp only [Category.assoc, Iso.hom_inv_id_map_assoc]
  have h3 := solve (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))))
    (((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
      (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).app _).symm ≪≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).mapIso
        (o.normalIso J s)) _ _ _ _
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).mapIso (o.normalIso I s))
    (o.normalIso_footprintMap h s)
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ h3).trans ((Functor.map_comp _ _ _).trans
    (Sheaf.pullback_map_sheafCompose_map_comp_sheafComposeIhomCompIhomIso_hom_app_comp_map_assoc
      _ _ _ _ _ _)))

omit [Finite S] in
/-- **The slice comparison at `s` and the inverse of `o.normalIso I s`, through the square of
footprint maps.** With the notation of
`pullback_map_regStratumSliceNormalOrientationIso_comp_pullback_map_normalIso_inv`, write
`ψ_t : Y_J^t ↓∩ C_IJ → Y_I^t` for the footprint map and `ι_I : Y_I^t → Y_I^s` for the inclusion,
so that `ι_I ∘ ψ_t = ψ_s ∘ ι`. The pullback along `ι` of
`σ.regStratumSliceNormalOrientationIso k h s`, followed by the identifications
`ι^* ψ_s^* ≅ (ψ_s ∘ ι)^* ≅ ψ_t^* ι_I^*` of that square and by `ψ_t^* ι_I^*` of the inverse of
`o.normalIso I s`, is the composite of that lemma followed by the same identifications.

This is the pair of the right side of `restrictNormalIso_footprintMap_iff` in which the
orientation data at `s` meet the slice comparison of `σ`, there inside the twist by
`k ⊗ o.restrictLine s t` once `ψ_t^*` is moved inside it. -/
@[reassoc]
theorem pullback_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        (σ.regStratumSliceNormalOrientationIso k h s).hom ≫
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
          (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h s t)).app _).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map
          (o.normalIso I s).inv) =
    (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                (o.normalIso J s).inv ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                      (𝒜.regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                    (by rfl)).app _).inv) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom
                  ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))).map
                (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                    (𝒜.regLocusSlice h)))
                  (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (𝒜.regLocusSliceInterFootprint h
                      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                  (by
                    ext x
                    exact congrArg Subtype.val
                      (𝒜.coe_regLocusSliceInterFootprint_apply h
                        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) x))).app _).inv)) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _) ≫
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
          (σ.ofHom_regLocusSliceInterFootprint_comp_ofHom_inclusion h s t)).app _).inv := by
  -- move the inverse of `o.normalIso I s` before the pullback isomorphisms of the square
  exact (whisker_eq _ ((whisker_eq _ (Sheaf.pullbackCompIsoOfEq_inv_naturality _ _).symm).trans
    (Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc _ _ _).symm)).trans
    (o.pullback_map_regStratumSliceNormalOrientationIso_comp_pullback_map_normalIso_inv_assoc s h t
      _)

omit [Finite S] in
/-- **The footprint compatibility of `o` at `t`, through the restricted line.** For `I ⊆ J` and
`t ≤ s`, write `C = Y_J^t ↓∩ C_IJ`, `ι : C → Y_J^t` and `ψ : C → Y_I^t` for its inclusion and its
footprint map, `L_s = k ⊗ o_s`, `L = k ⊗ (o_t ⊗ o_s^∨)`, `Λ = k ⊗ o(E_(J∖I))` and, for `K = I, J`,
`N_K : Hom(L, Hom(L_s, j_t^* o_(X_K^reg))) ⟶ o_(Y_K^t)` for the uncurrying
`Sheaf.sheafComposeIhomTensorIso L_s L`, the precomposition with the inverse of
`o.restrictLineBaseChangeIso s t : L_s ⊗ L ≅ k ⊗ o_t` and `o.normalIso K t`. Then the twist by
`Λ` of `ι^* N_J`, followed by `σ.regStratumSliceNormalOrientationIso k h t`, is the composite of

* the twists by `L` and, inside it, by `L_s` moved past `ι^*`;
* the swap of `Λ` past `L`, and then, inside the twist by `L`, past `L_s`;
* inside the twists by `L` and `L_s`, the slice comparison `𝒜.regLocusSliceNormalOrientationIso
  k h` restricted to `C`, with the identifications of iterated pullbacks, as in
  `normalIso_footprintMap`;
* the twists by `L_s` and by `L` moved back past `ψ^*`, and `ψ^* N_I`.

This is `o.normalIso_footprintMap h t`, in which the twist by `k ⊗ o_t` is replaced by the twists
by `L` and `L_s` along the currying and `restrictLineBaseChangeIso`. -/
theorem normalIso_footprintMap_restrictLine :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
          ((Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
              (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
            (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
            (o.normalIso J t).hom)) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom =
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
              (ofHom (ContinuousMap.subtypeVal
                (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).hom.app _)) ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
        (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                      (𝒜.regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                    (by rfl)).app _).inv) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom
                  ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))).map
                (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))
                  (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (𝒜.regLocusSliceInterFootprint h
                      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
                  (by
                    ext x
                    exact congrArg Subtype.val
                      (𝒜.coe_regLocusSliceInterFootprint_apply h
                        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) x))).app _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
            (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
          (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
          (o.normalIso I t).hom) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- The swap of `Λ` past `k ⊗ o_t`, moved along the precomposition with `β⁻¹`.
  have hp :=
    Sheaf.sheafCompose_map_sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app
    (o.restrictLineBaseChangeIso s t).inv
    (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
    ((Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t)))).obj
        (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))))
  have hE := o.normalIso_footprintMap h t
  simp only [Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k
    (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))), Category.assoc] at hE
  -- `ι^*` and `ψ^*` of the uncurrying and of `pre β⁻¹`, with the twists moved past them
  simp only [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k) _)]
  rw [TopCat.Sheaf.pullback_map_sheafComposeIhomTensorIso_inv_app,
    TopCat.Sheaf.pullback_map_sheafComposeIhomTensorIso_inv_app]
  simp only [Category.assoc]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  -- the field at `t`, and the moves of the twists past `ψ^*` that cancel
  simp only [Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k
    (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))), Category.assoc]
  rw [hE, TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  simp only [Iso.inv_hom_id_app_assoc]
  dsimp only [Functor.comp_obj]
  -- The swap in the field lives on the slice written as the preimage
  -- `⇑(ContinuousMap.subtypeVal _) ⁻¹' C_IJ`, `hp` on the same space written as `Y_J^t ↓∩ C_IJ`,
  -- so `rw` does not match them.
  erw [reassoc_of% hp]
  rw [Sheaf.map_sheafComposeIhomTensorIso_inv_app_comp_sheafComposeIhomCompIhomIso_hom_app_assoc]
  conv_rhs => rw [← Functor.map_comp_assoc
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  -- The identity left sits at an object written through a composite functor.
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id, Category.assoc,
    Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))))]
  -- the slice comparison moved past the uncurrying and `pre β⁻¹`
  rw [Sheaf.sheafComposeIhomTensorIso_inv_naturality_assoc,
    NatTrans.naturality_assoc (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv))]
  -- The two sides differ only in how the slice `Y_J^t ↓∩ C_IJ` is written.
  rfl

/-- **The right side of the restricted footprint equation of `σ`, through the field at `s`.**
For `I ⊆ J` and `t ≤ s`, with the notation of
`pullback_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv`, write
`ψ : Y_J^t ↓∩ C_IJ → Y_I^t` for the footprint map, `L = k ⊗ o.restrictLine s t`, `φ` and `φ'` for
the homeomorphisms `σ.restrictRegStratumSliceHomeomorph h s t` and
`σ.restrictRegLocusSliceHomeomorph h s` from the slices of the restricted data, `f` for the
inclusion of the slice `Y'_J^t ↓∩ C'_IJ` of the restricted data in `C'_IJ`, and, for a sheaf `Z`
on `C'_IJ`, `β : φ_* f^* Z ⟶ ι^* φ'_* Z` for the inverse of the base change isomorphism
`Sheaf.pullbackPushforwardBaseChangeIsoOfIso` at `Z`. Let
`p : X₀ ⟶ φ_* W` and `q : φ_* W ⟶ φ_* f^* Z` be morphisms of sheaves on `Y_J^t ↓∩ C_IJ`, and
`a : φ'_* Z ⟶ Y₁` and `b` morphisms of sheaves on `Y_J^s ↓∩ C_IJ`, `b` ending at the source of
`σ.regStratumSliceNormalOrientationIso k h s`.

Then the twist by `L` of `p ≫ q ≫ β`, of the pullback along `ι` of `a ≫ b` followed by that
slice comparison, and of the identifications of the square of footprint maps, followed by the
move of the twist by `L` past `ψ^*` and by `ψ^*` of a morphism that starts with the twist by
`L` of `ι_I^*` of the inverse of `o.normalIso I s`, equals the twist by `L` of `p ≫ q ≫ β`,
of the pullback along `ι` of `a ≫ b` and of the right side of
`pullback_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv` (the pullback along `ι` of
the inverse of `o.normalIso J s` on the slice, the moves of the twists by `Λ = k ⊗ o(E_(J∖I))`
and `k ⊗ o_s` past the pullbacks, the swap of `Λ` past `k ⊗ o_s` and the slice comparison
`𝒜.regLocusSliceNormalOrientationIso k h` restricted to the stratum of `s`), followed by the
same move of the twist by `L` and by `ψ^*` of the rest of that morphism.

Here the rest is the move of the twist by `k ⊗ o_s` past `ι_I^*`, the identification
`ι_I^* j_s^* ≅ j_t^*`, the currying, the precomposition with the inverse of
`o.restrictLineBaseChangeIso s t` and `o.normalIso I t`. The left side has the steps, the
grouping and the spelling of the objects of the right side of the equation of `σ` in
`restrictNormalIso_footprintMap_iff` after the swap of `Λ` past `L`, so `rw` with this lemma
applies to that right side and removes `σ.regStratumSliceNormalOrientationIso k h s` and the
inverse of `o.normalIso I s` from it. -/
theorem sheafCompose_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv
    {X₀ W Z : Sheaf (ModuleCat.{u} k) _}
    {Y₁ : Sheaf (ModuleCat.{u} k) (of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))}
    (p : X₀ ⟶ (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
      (σ.restrictRegStratumSliceHomeomorph h s t)).hom).obj W)
    (q : (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).obj W ⟶
      (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).obj
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.subtypeVal
          ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
            ((σ.restrictAtlas s).regLocusSlice h)))).obj Z))
    (a : (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
      (σ.restrictRegLocusSliceHomeomorph h s)).hom).obj Z ⟶ Y₁)
    (b : Y₁ ⟶ (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        (p ≫ q ≫ (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
            (σ.ofHom_restrictPreimage_comp_restrictRegLocusSliceHomeomorph h s t)).inv.app Z ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (a ≫ b ≫ (σ.regStratumSliceNormalOrientationIso k h s).hom) ≫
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
          (o.normalIso I t).hom) =
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        (p ≫ q ≫ (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
            (σ.ofHom_restrictPreimage_comp_restrictRegLocusSliceHomeomorph h s t)).inv.app Z ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map (a ≫ b) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
                (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                ((Sheaf.pullback (ModuleCat.{u} k)
                  (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                    (o.normalIso J s).inv ≫
                  (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                    (ofHom (ContinuousMap.subtypeVal
                      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom ((ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).hom.app _) ≫
          (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                (ofHom ((ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
                  (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                ((sheafCompose _ (ihom (ModuleCat.of k
                    (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                    (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
                      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                        (f := ofHom
                          ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                            (𝒜.regLocusSlice h)))
                        (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                        (by rfl)).app _).inv) ≫
                  (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                      (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                        (𝒜.regLocusSlice h)))).inv.app _ ≫
                  (Sheaf.pullback (ModuleCat.{u} k) (ofHom
                      ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                        (𝒜.regLocusSlice h)))).map
                    (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                      (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                        (𝒜.regLocusSlice h)))
                      (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                      (f := ofHom (𝒜.regLocusSliceInterFootprint h
                          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
                      (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                      (by
                        ext x
                        exact congrArg Subtype.val
                          (𝒜.coe_regLocusSliceInterFootprint_apply h
                            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s) x))).app _).inv)) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
              (ofHom (𝒜.regLocusSliceInterFootprint h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _) ≫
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
              ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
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
  -- `ι^*` of the slice comparison split off `ι^*` of `a ≫ b`
  rw [← Category.assoc a b, Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom ((ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)).restrictPreimage
      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))]
  -- Rewrite the right side of the field at `s` back to its left side. The twists in that lemma
  -- live on the slice written as the preimage of `Y_J^s ↓∩ C_IJ` under the inclusion, here on
  -- the same space written as `Y_J^t ↓∩ C_IJ`, so `rw` does not match them.
  erw [← o.pullback_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv s h t]
  -- `ψ^*` of the inverse of `o.normalIso I s` moved inside the twist by `L`
  simp only [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k) (ofHom
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))),
    Functor.map_comp (sheafCompose (Opens.grothendieckTopology (TopCat.of (σ.regStratumIic I t)))
      (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))), Category.assoc]
  conv_lhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  refine (Functor.map_comp_assoc _ _ _ _).symm.trans ?_
  -- The two sides agree up to how the slice `Y_J^t ↓∩ C_IJ` is written, which `rw` and `simp`
  -- do not see through: the slice of `ι` and the slice of the twists of the lemma above.
  rfl

/-- **The left side of the restricted footprint equation of `σ`, through the footprint field at
`t`.** For `I ⊆ J` and `t ≤ s`, write `C = Y_J^t ↓∩ C_IJ`, `ι : C → Y_J^t`, `ψ : C → Y_I^t`,
`ι_s : Y_J^t → Y_J^s`, `L_s = k ⊗ o_s`, `L = k ⊗ (o_t ⊗ o_s^∨)`, `Λ = k ⊗ o(E_(J∖I))` and `N_I`
as in `normalIso_footprintMap_restrictLine`. The left side of the equation of `σ` in
`restrictNormalIso_footprintMap_iff` is the composite of:

* inside the twist by `Λ`: the move of `Hom(L, -)` past the pullback to the slice of the
  restricted atlas, pushed forward along `restrictRegStratumSliceHomeomorph h s t`, the base
  change of the square of the slices, and `ι^*` of the move of `Hom(L, -)` back past the
  pushforward along `restrictRegStratumIicHomeomorph J s t`;
* still inside the twist by `Λ`: the move of `Hom(L, -)` past `ι^*`, and inside the twist by
  `L` the pullback along `ι` of the base change along `restrictRegLocusHomeomorph J s`, of
  `ι_s^*` of `restrictRegLocusOrientationSheafIso k J s` and of the inverse of `o.normalIso J s`,
  and of the move of `Hom(L_s, -)` past `ι_s^*` with `ι_s^* j_s^* ≅ j_t^*`, followed by the move
  of `Hom(L_s, -)` past `ι^*`;
* the swaps of `Λ` past `L` and past `L_s`, the restriction to `C` of the slice comparison
  `𝒜.regLocusSliceNormalOrientationIso k h`, the moves of the twists back past `ψ^*`, and
  `ψ^* N_I`, as in the right side of `normalIso_footprintMap_restrictLine`.

That is, the inverse of `restrictRegStratumIicOrientationSheafIso k J s t` at the end of
`o.restrictNormalPushforwardIso s J t` cancels against its morphism, and the steps of the twist
by `Λ` of `ι^* N_J` followed by the slice comparison of `σ` at `t` are rewritten by
`normalIso_footprintMap_restrictLine`. -/
@[reassoc]
theorem pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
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
            (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t)).hom
              _).inv ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((Sheaf.pullback (ModuleCat.{u} k)
                (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
                ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
                    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
                    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
                    (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph J s
                      t)).inv.app _ ≫
                  (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
                    (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)))).map
                    ((σ.restrictRegLocusOrientationSheafIso k J s).hom ≫ (o.normalIso J s).inv) ≫
                  (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                    (ofHom (ContinuousMap.inclusion
                      (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)))).hom.app
                    _ ≫
                  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
                    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                      (f := ofHom (ContinuousMap.inclusion
                        (regStratumIic_subset_regStratumIic (σ := σ) (I := J) t.property)))
                      (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s)))
                      (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t)))
                      (by ext; rfl)).hom.app _)) ≫
              (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (ContinuousMap.subtypeVal
                  (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).hom.app _)) ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
        (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                      (𝒜.regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                    (by rfl)).app _).inv) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom
                  ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))).map
                (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J t)).restrictPreimage
                    (𝒜.regLocusSlice h)))
                  (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom (𝒜.regLocusSliceInterFootprint h
                      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
                  (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
                  (by
                    ext x
                    exact congrArg Subtype.val
                      (𝒜.coe_regLocusSliceInterFootprint_apply h
                        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) x))).app _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
            (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
          (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
          (o.normalIso I t).hom) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- the transport of orientation sheaves of `Y_J^t` cancels against its inverse
  rw [restrictNormalPushforwardIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- the twist by `Λ` of `ι^* N_J`, followed by the slice comparison at `t`
  have hN := o.normalIso_footprintMap_restrictLine s h t
  simp only [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
    (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))), Functor.map_comp (sheafCompose _ (ihom
      (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))),
    Category.assoc] at hN ⊢
  rw [hN]
  -- the transport steps agree; `ι^*` moves inside the twist by `L`
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ ?_))
  rw [← Functor.map_comp_assoc, Sheaf.pullbackSheafComposeIso_hom_naturality,
    Functor.map_comp_assoc]
  simp only [Functor.map_comp, Category.assoc]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
