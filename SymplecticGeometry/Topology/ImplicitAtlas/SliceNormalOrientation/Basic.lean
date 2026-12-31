/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic

/-!
# The slice comparison of orientation sheaves on the slice of `X_J^reg` over `X_I^reg`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`. The slice `C = regLocusSlice h` of the
regular locus `X_J^reg` over `X_I^reg` is the slice of the normal coordinate `s_(J∖I)`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`), and its footprint map
`ψ_C = regLocusSliceFootprint h : C → X_I^reg` is a local homeomorphism
(`TauCeti.ImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint`). This file names
the isomorphism

`Φ^C_IJ : Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg)) ≅ ψ_C^* o_(X_I^reg)`

of sheaves of `k`-modules on `C`, where `i : C → X_J^reg` is the inclusion and
`E_(J∖I) = ∏_(α ∈ J∖I) E_α`; its source is the twisted sheaf
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedOrientationSheaf`, built from the pullback
`i^* o_(X_J^reg)`, which is named
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceOrientationSheaf`. It is
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso`, the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of `s_(J∖I)` followed by the
inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ_C`. At a
point of the manifold interior of `C`, its stalk map is read through the normal factor of the slice
on stalks: `stalkFunctor_map_regLocusSliceNormalOrientationIso_hom`, from
`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom`.

For sets `Y` of `X_J^reg` and `Y'` of `X_I^reg` such that a point of `C` lies in `Y` exactly when
its footprint lies in `Y'`, `regLocusSliceInterNormalOrientationIso` restricts `Φ^C_IJ` to the part
`Y ↓∩ C` of the slice. It goes from the twisted pullback of the orientation sheaf of `X_J^reg`
through `Y` to the pullback of that of `X_I^reg` through `Y'` along the footprint map
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint : Y ↓∩ C → Y'`. It begins with
`regLocusSliceInterTwistedOrientationIso`, which identifies its source with the pullback along the
inclusion `Y ↓∩ C → C` of the twisted orientation sheaf on `C`.

The slice comparison over the regular zeros, `regZeroSetSliceNormalOrientationIso` in
`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`, is defined as this isomorphism
for the regular zero sets, `Y = Z_J` and `Y' = Z_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space) and 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`, which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in
  `X_J^reg`, the slice over `X_I^reg`, with that of `X_J^reg` twisted by the orientation line of
  `E_(J∖I)`), and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open SymplecticGeometry CategoryTheory TopCat TensorProduct Set.Notation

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

/-- **The orientation sheaf of `X_J^reg` restricted to the slice** `C = regLocusSlice h` of
`X_J^reg` over `X_I^reg`, for `I ⊆ J`: the pullback `i^* o_(X_J^reg)`
(`TopCat.Sheaf.pullback`) of the orientation sheaf of `X_J^reg` along the inclusion
`i : C → X_J^reg`. Twisted by the orientation line of the normal factor, it gives
`regLocusSliceTwistedOrientationSheaf`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- pullback, for instance through `Sheaf.pullbackSheafComposeIso` and `Sheaf.stalkPullbackIso`.
abbrev regLocusSliceOrientationSheaf {I J : Finset A} (h : I ⊆ J) :
    (TopCat.of (𝒜.regLocusSlice h)).Sheaf (ModuleCat.{w} k) :=
  letI := 𝒜.regLocusChartedSpace J
  (Sheaf.pullback (ModuleCat.{w} k)
    (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
    (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))

theorem regLocusSliceOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSliceOrientationSheaf k h =
      letI := 𝒜.regLocusChartedSpace J
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
        (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) :=
  (rfl)

/-- **The twisted orientation sheaf on the slice** `C = regLocusSlice h` of `X_J^reg` over
`X_I^reg`, for `I ⊆ J`. With `i : C → X_J^reg` the inclusion and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`,
this is the sheaf `Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` of `k`-modules on `C`: the pullback to
`C` of the orientation sheaf of `X_J^reg`, twisted by the orientation line of the normal factor.
It is the source of the slice comparison `regLocusSliceNormalOrientationIso`. -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- `sheafCompose` of an internal hom of a pullback, as for `regZeroSetTwistedOrientationSheaf`.
abbrev regLocusSliceTwistedOrientationSheaf {I J : Finset A} (h : I ⊆ J) :
    (TopCat.of (𝒜.regLocusSlice h)).Sheaf (ModuleCat.{w} k) :=
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
    (𝒜.regLocusSliceOrientationSheaf k h)

theorem regLocusSliceTwistedOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSliceTwistedOrientationSheaf k h =
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        (𝒜.regLocusSliceOrientationSheaf k h) :=
  (rfl)

/-- **The slice comparison of orientation sheaves on the slice** `C = regLocusSlice h` of
`X_J^reg` over `X_I^reg`, for `I ⊆ J`. With `i : C → X_J^reg` the inclusion,
`ψ_C = regLocusSliceFootprint h : C → X_I^reg` and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the
isomorphism `Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg)) ≅ ψ_C^* o_(X_I^reg)` of sheaves of `k`-modules
on `C`, for the charts of `C` as the slice of the normal coordinate `s_(J∖I)`
(`isNormalCoordinate_regLocusSlice`): the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`, which cancels the normal
directions of `C` against `k ⊗ o(E_(J∖I))`, followed by the inverse of the identification
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` of the orientation sheaf of
`C` with the pullback of that of `X_I^reg` along the local homeomorphism `ψ_C`
(`isLocalHomeomorph_regLocusSliceFootprint`). -/
def regLocusSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace I
    𝒜.regLocusSliceTwistedOrientationSheaf k h ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.regLocusChartedSpace I
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  (𝒜.isNormalCoordinate_regLocusSlice h).sliceOrientationSheafIso k ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
      (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).symm

theorem regLocusSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSliceNormalOrientationIso k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      (𝒜.isNormalCoordinate_regLocusSlice h).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
          (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).symm :=
  (rfl)

/-- The forward map of `regLocusSliceNormalOrientationIso` is that of the slice isomorphism
followed by the inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
for the footprint `ψ_C` of the slice. -/
theorem regLocusSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regLocusSliceNormalOrientationIso k h).hom =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      ((𝒜.isNormalCoordinate_regLocusSlice h).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
          (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv := by
  rw [regLocusSliceNormalOrientationIso_def, Iso.trans_hom, Iso.symm_hom]

/-- **The twisted orientation sheaf of `X_J^reg` on a part of the slice**, as a pullback of the
twisted orientation sheaf on the slice. Let `I ⊆ J` and `Y` be a set of `X_J^reg`. With
`ι : Y ↓∩ C → Y`, `j_Y : Y → X_J^reg`, `κ : Y ↓∩ C → C` and `i : C → X_J^reg` the inclusions, for
the slice `C = regLocusSlice h`, and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism

`Hom(k ⊗ o(E_(J∖I)), ι^* j_Y^* o_(X_J^reg)) ≅ κ^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))`

of sheaves of `k`-modules on `Y ↓∩ C`: inside the twist, the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of `ι^* j_Y^*` with `κ^* i^*` for the square of inclusions
(`TopCat.ofHom_preimageValInclusion_comp_subtypeVal`), followed by the move of the twist past `κ^*`
(`TopCat.Sheaf.pullbackSheafComposeIso`). Its target is the source of the pullback along `κ` of
`regLocusSliceNormalOrientationIso`, and `regLocusSliceInterNormalOrientationIso` begins with it
(`regLocusSliceInterTwistedOrientationIso_def`, `regLocusSliceInterTwistedOrientationIso_hom`). -/
def regLocusSliceInterTwistedOrientationIso {I J : Finset A} (h : I ⊆ J)
    (Y : Set (𝒜.regLocus J)) :
    letI := 𝒜.regLocusChartedSpace J
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (Y ↓∩ 𝒜.regLocusSlice h)))).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y))).obj
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))) ≅
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).obj
        (𝒜.regLocusSliceTwistedOrientationSheaf k h) :=
  letI := 𝒜.regLocusChartedSpace J
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
      ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (f := ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))
        (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
        (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).symm ≪≫
    ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).app _).symm

theorem regLocusSliceInterTwistedOrientationIso_def {I J : Finset A} (h : I ⊆ J)
    (Y : Set (𝒜.regLocus J)) :
    𝒜.regLocusSliceInterTwistedOrientationIso k h Y =
      letI := 𝒜.regLocusChartedSpace J
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))
            (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
            (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).symm ≪≫
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).app _).symm :=
  (rfl)

/-- The forward map of `regLocusSliceInterTwistedOrientationIso`. With the notation there, it is,
inside the twist, the identification of `ι^* j_Y^*` with `(j_Y ∘ ι)^*` followed by that of
`(i ∘ κ)^*` with `κ^* i^*`, and then the move of the twist past `κ^*`. -/
theorem regLocusSliceInterTwistedOrientationIso_hom {I J : Finset A} (h : I ⊆ J)
    (Y : Set (𝒜.regLocus J)) :
    (𝒜.regLocusSliceInterTwistedOrientationIso k h Y).hom =
      letI := 𝒜.regLocusChartedSpace J
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (f := ofHom (ContinuousMap.subtypeVal (Y ↓∩ 𝒜.regLocusSlice h)))
              (g := ofHom (ContinuousMap.subtypeVal Y)) rfl).app _).hom ≫
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (f := ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))
              (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
              (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).inv) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).inv.app _ := by
  rw [regLocusSliceInterTwistedOrientationIso_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    TopCat.Sheaf.pullbackCompIsoOfComm_inv_app]

/-- **The slice comparison restricted to a part of the slice.** Let `I ⊆ J`, let `Y` be a set of
`X_J^reg` and `Y'` a set of `X_I^reg` such that a point of the slice `C = regLocusSlice h` lies in
`Y` exactly when its footprint lies in `Y'`. With `ι : Y ↓∩ C → Y`, `j_Y : Y → X_J^reg` and
`j_(Y') : Y' → X_I^reg` the inclusions, `ψ = regLocusSliceInterFootprint h hY : Y ↓∩ C → Y'` and
`E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism

`Hom(k ⊗ o(E_(J∖I)), ι^* j_Y^* o_(X_J^reg)) ≅ ψ^* j_(Y')^* o_(X_I^reg)`

of sheaves of `k`-modules on `Y ↓∩ C`: the pullback of `regLocusSliceNormalOrientationIso` along
the inclusion `Y ↓∩ C → C`, between the identifications of iterated pullbacks
`TopCat.Sheaf.pullbackCompIsoOfComm` for the square of inclusions
(`TopCat.ofHom_preimageValInclusion_comp_subtypeVal`) and the square of footprint maps
(`ofHom_preimageValInclusion_comp_regLocusSliceFootprint`)
(`regLocusSliceInterNormalOrientationIso_def`, `regLocusSliceInterNormalOrientationIso_hom`). -/
def regLocusSliceInterNormalOrientationIso {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (Y ↓∩ 𝒜.regLocusSlice h)))).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y))).obj
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))) ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceInterFootprint h hY))).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal Y'))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.regLocusChartedSpace I
  𝒜.regLocusSliceInterTwistedOrientationIso k h Y ≪≫
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).mapIso
      (𝒜.regLocusSliceNormalOrientationIso k h) ≪≫
    ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (f := ofHom (𝒜.regLocusSliceInterFootprint h hY))
        (g := ofHom (ContinuousMap.subtypeVal Y'))
        (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY).symm).app _).symm

theorem regLocusSliceInterNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    𝒜.regLocusSliceInterNormalOrientationIso k h hY =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      𝒜.regLocusSliceInterTwistedOrientationIso k h Y ≪≫
        (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).mapIso
          (𝒜.regLocusSliceNormalOrientationIso k h) ≪≫
        ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (f := ofHom (𝒜.regLocusSliceInterFootprint h hY))
            (g := ofHom (ContinuousMap.subtypeVal Y'))
            (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY).symm).app _).symm :=
  (rfl)

/-- The forward map of `regLocusSliceInterNormalOrientationIso`. With the notation there, and
`κ : Y ↓∩ C → C`, `i : C → X_J^reg` the inclusions and `ψ_C = regLocusSliceFootprint h`, it is:
inside the twist, the identification of `ι^* j_Y^*` with `κ^* i^*`; the move of the
twist past `κ^*`; `κ^*` of the forward map of `regLocusSliceNormalOrientationIso`; and the
identifications of `κ^* ψ_C^*` with `(ψ_C ∘ κ)^*` and of that with `ψ^* j_(Y')^*`. -/
theorem regLocusSliceInterNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    (𝒜.regLocusSliceInterNormalOrientationIso k h hY).hom =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace I
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _).hom ≫
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (f := ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))
              (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
              (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).inv) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))).map
          (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)))
            (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (𝒜.regLocusSliceInterFootprint h hY))
            (g := ofHom (ContinuousMap.subtypeVal Y'))
            (𝒜.ofHom_preimageValInclusion_comp_regLocusSliceFootprint h hY).symm).app _).inv := by
  rw [regLocusSliceInterNormalOrientationIso_def, Iso.trans_hom,
    regLocusSliceInterTwistedOrientationIso_hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    TopCat.Sheaf.pullbackCompIsoOfComm_inv_app, Category.assoc]

/-- **The stalks of the slice comparison on the slice at interior points.** For `I ⊆ J`, let `x`
be a point of the slice `C = regLocusSlice h` in its manifold interior, for its charts as the slice
of the normal coordinate `s_(J∖I)`. Read a germ `s` at `x` of `Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))`
as a linear map `f` from `k ⊗ o(E_(J∖I))` to the stalk at `x` of the orientation sheaf of
`X_J^reg`, through `TopCat.Presheaf.stalkCompIso` and the inverse of
`TopCat.Sheaf.stalkPullbackIso` along the inclusion `i : C → X_J^reg`. Then the stalk map at `x` of
`regLocusSliceNormalOrientationIso` sends `s` to the image, under the stalk map at `x` of the
inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ_C`, of the
element of the stalk at `x` of the orientation sheaf of `C` that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to `f` through the normal factor of the
slice on stalks, `SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`. -/
theorem stalkFunctor_map_regLocusSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regLocusSlice h)
    (hx : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      x ∈ (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).interior (𝒜.regLocusSlice h))
    (s : letI := 𝒜.regLocusChartedSpace J
      ↑(Presheaf.stalk (X := TopCat.of (𝒜.regLocusSlice h))
        (𝒜.regLocusSliceTwistedOrientationSheaf k h).obj x)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regLocusSlice h)) x).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom.hom s =
      (Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (𝒜.regLocusSlice h)) x).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
          (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv.hom
        (Module.Invertible.linearMapEquivOfEquivTensor
          ((𝒜.isNormalCoordinate_regLocusSlice h).orientationSheafStalkEquiv k x
            (((𝒜.isNormalCoordinate_regLocusSlice h).mem_interior_iff _).1 hx) hx)
          (((Presheaf.stalkCompIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (X := TopCat.of (𝒜.regLocusSlice h)) x
              (𝒜.regLocusSliceOrientationSheaf k h).presheaf).hom s ≫
            (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
              (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
              (orientationSheaf k (𝒜.regLocus J)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) x).inv).hom)) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  rw [regLocusSliceNormalOrientationIso_hom, Sheaf.stalkFunctor_map_comp_hom_apply]
  exact congrArg _
    ((𝒜.isNormalCoordinate_regLocusSlice h).stalkFunctor_map_sliceOrientationSheafIso_hom k
      ⟨x, hx⟩ s)

end TauCeti.ImplicitAtlasWithBoundary

end
