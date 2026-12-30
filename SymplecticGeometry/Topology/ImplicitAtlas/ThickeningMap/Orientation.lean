/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationPullback

/-!
# The orientation comparisons along a map of thickenings

Let `𝒜'` and `𝒜` be implicit atlases with boundary of the same virtual dimension `d`, with the
same index set, groups and obstruction spaces, and let
`F : 𝒜'.toCore.ThickeningMap g 𝒜.toCore` be a map of thickenings over a continuous map
`g : X' → X` (`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic`). At a finite `I`
where `f_I : X'_I → X_I` is a local homeomorphism, so is the map `X'_I^reg → X_I^reg` of the
regular loci (`TauCeti.ImplicitAtlas.Core.ThickeningMap.isLocalHomeomorph_regLocusMap`), and the
general comparisons along a local homeomorphism of
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback` apply to it, with the
square `TauCeti.ImplicitAtlas.Core.ThickeningMap.ofHom_subtypeVal_comp_regLocusMap` of the
regular zero sets. This file states those cases once, for every map of thickenings:

* `TauCeti.ImplicitAtlas.Core.ThickeningMap.regLocusOrientationIso`: the pullback along
  `X'_I^reg → X_I^reg` of the orientation sheaf of `X_I^reg` is that of `X'_I^reg`;
* `TauCeti.ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso`: the same for the
  restrictions `regZeroSetOrientationSheaf` to the regular zero sets, along `Z'_I → Z_I`;
* `TauCeti.ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso`: the same for the
  twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨`.

Each is equivariant for `Γ_I` (`isHom_regLocusOrientationIso_hom`,
`isHom_regZeroSetOrientationIso_hom`, `isHom_regZeroSetTwistedOrientationIso_hom`), since the
maps of `F` intertwine the actions (`regLocusMap_regLocusAct`, `regZeroSetMap_restrictAction`).

For `I ⊆ J`, where `f_I` and `f_J` are local homeomorphisms, the slice comparisons
`regLocusSliceNormalOrientationIso` and `regZeroSetSliceNormalOrientationIso` of `𝒜'` and `𝒜`
correspond under the maps `regLocusSliceMap` and `regZeroSetSliceMap` of `F` and the comparisons
above at `I` and `J`:

* `TauCeti.ImplicitAtlas.Core.ThickeningMap`
  `.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso`;
* `TauCeti.ImplicitAtlas.Core.ThickeningMap`
  `.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`.

They are the cases of the general statements of
`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationPullback`, whose slice
hypotheses `F` satisfies by the lemmas of `ThickeningMap/Basic.lean`, and whose normal
coordinates agree, `s_(J∖I) ∘ f_J = s'_(J∖I)`, by the field `kuranishi_thickeningMap`.

The summands of a union of atlases (`TauCeti.ImplicitAtlasWithBoundary.thickeningMapInl` and
`TauCeti.ImplicitAtlasWithBoundary.thickeningMapInr`, whose maps are open embeddings) are the cases
used in `SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationUnion`, and the maps of a
shrinking (`TauCeti.ImplicitAtlasWithBoundary.Shrinking`, open embeddings by
`isOpenEmbedding_thickeningMap`) those used in
`SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationShrinking`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`, and the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`), §5.2 (maps of atlases) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlas.Core.ThickeningMap

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T' T : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X} {d : ℤ}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {g : C(X', X)}
  (F : 𝒜'.toCore.ThickeningMap g 𝒜.toCore) (k : Type w)

section Ring

variable [Ring k]

/-! ### The regular loci -/

/-- **The orientation sheaves of the regular loci along a map of thickenings.** If `f_I` is a
local homeomorphism, the pullback along the map `X'_I^reg → X_I^reg` of `F` of the orientation
sheaf of the regular locus of `𝒜` at `I` is isomorphic to that of `𝒜'`, each for its charts
`regLocusChartedSpace`: the case of `regLocusOrientationPullbackIso` for that map, whose models
have equal dimensions (`regLocusDim_eq_regLocusDim`). -/
def regLocusOrientationIso {I : Finset A} (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (F.regLocusMap I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I)) :=
  𝒜'.regLocusOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (F.isLocalHomeomorph_regLocusMap hF)

theorem regLocusOrientationIso_def {I : Finset A} (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    F.regLocusOrientationIso k hF =
      𝒜'.regLocusOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (F.isLocalHomeomorph_regLocusMap hF) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci along a map of thickenings
is equivariant**: `regLocusOrientationIso` is a morphism from the pullback along
`X'_I^reg → X_I^reg` of `regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to that of
`𝒜'` at `I`. -/
theorem isHom_regLocusOrientationIso_hom {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback (ofHom (F.regLocusMap I))
        (F.regLocusMap_regLocusAct I))
      (𝒜'.regLocusOrientationSheafEquivariantStructure k I)
      (F.regLocusOrientationIso k hF).hom :=
  𝒜'.isHom_regLocusOrientationPullbackIso_hom 𝒜 k _ _ (F.regLocusMap_regLocusAct I)

end Ring

section CommRing

variable [CommRing k]

/-! ### The regular zero sets -/

/-- **The orientation sheaves of the regular zero sets along a map of thickenings.** If `f_I` is
a local homeomorphism, the pullback along the map `Z'_I → Z_I` of `F` of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of `𝒜` at `I`
is isomorphic to the restriction to `Z'_I` of that of `𝒜'`: the case of
`regZeroSetOrientationPullbackIso` for the maps `regLocusMap` and `regZeroSetMap` of `F` and their
square `ofHom_subtypeVal_comp_regLocusMap`. -/
def regZeroSetOrientationIso {I : Finset A} (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (F.regZeroSetMap I))).obj
        (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I :=
  𝒜'.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (F.ofHom_subtypeVal_comp_regLocusMap I) (F.isLocalHomeomorph_regLocusMap hF)

theorem regZeroSetOrientationIso_def {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    F.regZeroSetOrientationIso k hF =
      𝒜'.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (F.ofHom_subtypeVal_comp_regLocusMap I) (F.isLocalHomeomorph_regLocusMap hF) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets along a map of
thickenings is equivariant**: `regZeroSetOrientationIso` is a morphism from the pullback along
`Z'_I → Z_I` of the restriction to `Z_I` of `regLocusOrientationSheafEquivariantStructure` of `𝒜`
at `I` to the restriction to `Z'_I` of that of `𝒜'` at `I`. -/
theorem isHom_regZeroSetOrientationIso_hom {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback (ofHom (F.regZeroSetMap I))
        (F.regZeroSetMap_restrictAction I))
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜'.regZeroSet I)
        (𝒜'.mapsTo_regLocusAct_regZeroSet I))
      (F.regZeroSetOrientationIso k hF).hom :=
  𝒜'.isHom_regZeroSetOrientationPullbackIso_hom 𝒜 k _ _ _ (F.regLocusMap_regLocusAct I)

/-! ### The twisted sheaves on the regular zero sets -/

/-- **The twisted orientation sheaves of the regular zero sets along a map of thickenings.** If
`f_I` is a local homeomorphism, the pullback along the map `Z'_I → Z_I` of `F` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜`, the twist of `regZeroSetOrientationSheaf` by `k ⊗ o(E_I)`, is
isomorphic to the sheaf `o_(X'_I^reg) ⊗ o_(E_I)^∨` of `𝒜'`: the case of
`regZeroSetTwistedOrientationPullbackIso` for the maps `regLocusMap` and `regZeroSetMap` of
`F`. -/
def regZeroSetTwistedOrientationIso {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (F.regZeroSetMap I))).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k I) ≅
      𝒜'.regZeroSetTwistedOrientationSheaf k I :=
  𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (F.ofHom_subtypeVal_comp_regLocusMap I) (F.isLocalHomeomorph_regLocusMap hF)

theorem regZeroSetTwistedOrientationIso_def {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    F.regZeroSetTwistedOrientationIso k hF =
      𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (F.ofHom_subtypeVal_comp_regLocusMap I) (F.isLocalHomeomorph_regLocusMap hF) :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets along a map of
thickenings is equivariant**: `regZeroSetTwistedOrientationIso` is a morphism from the pullback
along `Z'_I → Z_I` of `regZeroSetOrientationEquivariantStructure` of `𝒜` at `I` to that of `𝒜'`
at `I`. -/
theorem isHom_regZeroSetTwistedOrientationIso_hom {I : Finset A}
    (hF : IsLocalHomeomorph (F.thickeningMap I)) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback (ofHom (F.regZeroSetMap I))
        (F.regZeroSetMap_restrictAction I))
      (𝒜'.regZeroSetOrientationEquivariantStructure k I)
      (F.regZeroSetTwistedOrientationIso k hF).hom :=
  𝒜'.isHom_regZeroSetTwistedOrientationPullbackIso_hom 𝒜 k _ _ _ (F.regLocusMap_regLocusAct I)

/-! ### The slice comparisons -/

/-- **The slice comparison on the slices of the regular loci along a map of thickenings.** For
`I ⊆ J` with `f_I` and `f_J` local homeomorphisms, let `C` be the slice of `X_J^reg` over
`X_I^reg`, `C'` that of `X'_J^reg` over `X'_I^reg`, `j_C : C' → C` the map `regLocusSliceMap h`
of `F`, `i`, `i'` the inclusions of `C`, `C'` in the regular loci, and `ψ_C`, `ψ_C'` the footprint
maps of the slices. Write `R_I`, `R_J` for the comparisons `regLocusOrientationIso` of the
orientation sheaves of the regular loci at `I` and `J`. Two morphisms from
`j_C^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C'^* o_(X'_I^reg)` agree:

* `j_C^*` of `regLocusSliceNormalOrientationIso` of `𝒜`, then the identification
  `j_C^* ψ_C^* ≅ ψ_C'^* (X'_I^reg → X_I^reg)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the
  square of the footprint maps, then `ψ_C'^*` of `R_I`;
* the twist moved past `j_C^*`, then the twist of the identification
  `j_C^* i^* ≅ i'^* (X'_J^reg → X_J^reg)^*` followed by `i'^*` of `R_J`, then
  `regLocusSliceNormalOrientationIso` of `𝒜'`.

The twisting line `k ⊗ o(E_(J∖I))` is the same for both atlases, and `s_(J∖I) ∘ f_J = s'_(J∖I)`,
so no comparison of orientation lines enters. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso
    {I J : Finset A} (h : I ⊆ J) (hI : IsLocalHomeomorph (F.thickeningMap I))
    (hJ : IsLocalHomeomorph (F.thickeningMap J)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜'.regLocusChartedSpace J
    letI := 𝒜'.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (F.regLocusSliceMap h))).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (F.ofHom_regLocusSliceMap_comp_regLocusSliceFootprint h)).hom.app
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regLocusSliceFootprint h))).map
        (F.regLocusOrientationIso k hI).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (F.regLocusSliceMap h))).hom.app
        (𝒜.regLocusSliceOrientationSheaf k h) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (F.ofHom_regLocusSliceMap_comp_subtypeVal h)).hom.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))
            (g := ofHom (F.regLocusMap J)) rfl).inv.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)))).map
            (F.regLocusOrientationIso k hJ).hom) ≫
      (𝒜'.regLocusSliceNormalOrientationIso k h).hom := by
  rw [regLocusOrientationIso_def, regLocusOrientationIso_def]
  exact 𝒜'.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso
    𝒜 k h (𝒜.regLocusDim_eq_regLocusDim 𝒜' I) (𝒜.regLocusDim_eq_regLocusDim 𝒜' J)
    (F.isLocalHomeomorph_regLocusMap hI) (F.isLocalHomeomorph_regLocusMap hJ)
    (fun y ↦ funext fun _ ↦ by
      simp only [kuranishiSdiff_apply, coe_regLocusMap_apply, F.kuranishi_thickeningMap])
    (F.regLocusSlice_subset_preimage_regLocusSlice h)
    (F.isOpenEmbedding_inclusion_regLocusSlice h).isLocalHomeomorph
    (F.restrictPreimage_comp_inclusion_regLocusSlice h)
    (F.regLocusSliceFootprint_regLocusSliceMap h)

/-- **The slice comparison over the regular zeros along a map of thickenings.** For `I ⊆ J` with
`f_I` and `f_J` local homeomorphisms, let `W` be the part of the regular zero set `Z_J` of `𝒜`
over `X_I^reg`, `W'` the part of `Z'_J` over `X'_I^reg`, `j_W : W' → W` the map
`regZeroSetSliceMap h` of `F`, `w`, `w'` the inclusions of `W`, `W'` in the regular zero sets,
and `ψ`, `ψ'` the footprint maps of `W`, `W'`. Write `𝓕_I`, `𝓕'_I` for the orientation sheaves
`regZeroSetOrientationSheaf` of the regular zero sets of `𝒜` and `𝒜'`, and `R_I`, `R_J` for the
comparisons `regZeroSetOrientationIso` between them at `I` and `J`. Two morphisms from
`j_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to `ψ'^* 𝓕'_I` agree:

* `j_W^*` of `regZeroSetSliceNormalOrientationIso` of `𝒜`, then the identification
  `j_W^* ψ^* ≅ ψ'^* (Z'_I → Z_I)^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the
  footprint maps, then `ψ'^*` of `R_I`;
* the twist moved past `j_W^*`, then the twist of the identification
  `j_W^* w^* ≅ w'^* (Z'_J → Z_J)^*` followed by `w'^*` of `R_J`, then
  `regZeroSetSliceNormalOrientationIso` of `𝒜'`.

It is the restriction to the regular zeros of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso
    {I J : Finset A} (h : I ⊆ J) (hI : IsLocalHomeomorph (F.thickeningMap I))
    (hJ : IsLocalHomeomorph (F.thickeningMap J)) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (F.regZeroSetSliceMap h))).map
        (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (F.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)).hom.app
        (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (F.regZeroSetOrientationIso k hI).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (F.regZeroSetSliceMap h))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (F.ofHom_subtypeVal_comp_regZeroSetMap h).symm).hom.app
            (𝒜.regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
            (F.regZeroSetOrientationIso k hJ).hom) ≫
      (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom := by
  rw [regZeroSetOrientationIso_def, regZeroSetOrientationIso_def]
  exact
    𝒜'.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationPullbackIso
    𝒜 k h (𝒜.regLocusDim_eq_regLocusDim 𝒜' I) (𝒜.regLocusDim_eq_regLocusDim 𝒜' J)
    (F.isLocalHomeomorph_regLocusMap hI) (F.isLocalHomeomorph_regLocusMap hJ)
    (F.ofHom_subtypeVal_comp_regLocusMap I) (F.ofHom_subtypeVal_comp_regLocusMap J)
    (F.ofHom_subtypeVal_comp_regZeroSetMap h)
    (F.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap h)
    (F.ofHom_regLocusSliceMap_comp_subtypeVal h)
    (F.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    (F.ofHom_regLocusSliceMap_comp_regLocusSliceFootprint h)
    (by
      rw [← regLocusOrientationIso_def, ← regLocusOrientationIso_def]
      exact F.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso k h
        hI hJ)

end CommRing

end TauCeti.ImplicitAtlas.Core.ThickeningMap

end
