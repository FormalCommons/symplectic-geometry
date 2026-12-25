/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate

/-!
# The slice isomorphism of `s_(J∖I)` along the footprint map of a slice of a slice

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) and
`I ⊆ J ⊆ K`. Write `C_IJ`, `C_JK` and `C_IK` for the slices
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice` of `X_J^reg` over `X_I^reg`, of `X_K^reg` over
`X_J^reg` and of `X_K^reg` over `X_I^reg`, each charted by
`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`, and `ψ_JK : C_JK → X_J^reg`
for the footprint map `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint`.

The map `s_(J∖I)` is a normal coordinate of `C_IJ ⊆ X_J^reg`, and `s_(J∖I) ∘ ψ_JK` is one of
`ψ_JK⁻¹(C_IJ) ⊆ C_JK` (`isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`). This
file states the naturality of the slice isomorphism under the local homeomorphism `ψ_JK`, in the
form
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`
of `SymplecticGeometry.IsNormalCoordinate`, on `C_IK`, which the inclusion identifies with
`ψ_JK⁻¹(C_IJ)`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSlicePreimageHomeomorph`). The pullbacks and the
comparisons of orientation sheaves are taken along the restriction
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprintRestrict : C_IK → C_IJ` of `ψ_JK` and
along the inclusion `C_IK → C_JK`
(`pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp`).
The slice `C_IK` keeps its own charts, those of the normal coordinate `s_(K∖I)`, so no
comparison of two chart structures on it is needed.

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

open CategoryTheory TopCat SymplecticGeometry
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

/-- **The slice isomorphism of `s_(J∖I)` along `ψ_JK`, on `C_IK`.** For `I ⊆ J ⊆ K`, write
`g : C_IK → C_IJ` for the restriction `regLocusSliceFootprintRestrict` of the footprint map
`ψ_JK`, `j : C_IK → C_JK` and `i : C_IJ → X_J^reg` for the inclusions, and `Λ = k ⊗ o(E_(J∖I))`. Two
morphisms `g^* Hom(Λ, i^* o_(X_J^reg)) ⟶ o_(C_IK)` agree:

* `g^*` of the slice isomorphism of `s_(J∖I)` on `C_IJ`, then the comparison of orientation
  sheaves along `g`;
* the twist moved past `g^*`, the identification `g^* i^* ≅ j^* ψ_JK^*` of the pullbacks along the
  two factorizations of `C_IK → X_J^reg`, `j^*` of the comparison along `ψ_JK` and the
  identification `j^* ≅ φ^* ι^*`, for the homeomorphism `φ : C_IK ≃ ψ_JK⁻¹(C_IJ)` of
  `regLocusSlicePreimageHomeomorph` and the inclusion `ι` of `ψ_JK⁻¹(C_IJ)` in `C_JK`; then the
  twist moved back before `φ^*`, `φ^*` of the slice isomorphism of `s_(J∖I) ∘ ψ_JK` on
  `ψ_JK⁻¹(C_IJ)`, and the comparison along `φ`.

All slices carry the charts of `isNormalCoordinate_regLocusSlice`. -/
theorem pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp
    {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).chartedSpace
    letI := (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK).chartedSpace
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))).map
        ((𝒜.isNormalCoordinate_regLocusSlice hIJ).sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSliceFootprintRestrict hIJ hJK)
        (𝒜.isLocalHomeomorph_regLocusSliceFootprintRestrict hIJ hJK)).hom =
    (Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))).obj
          (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
      (sheafCompose _
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))
            (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))
            (h := ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) ≫
              ofHom (𝒜.regLocusSliceFootprint hJK))
            (𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal hIJ hJK)).hom.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))
            (g := ofHom (𝒜.regLocusSliceFootprint hJK)) rfl).inv.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
              (𝒜.regLocusSliceFootprint hJK) (𝒜.isLocalHomeomorph_regLocusSliceFootprint hJK)).hom ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap)
            (g := ofHom (ContinuousMap.subtypeVal
              (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))
            (h := ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)))
            (𝒜.ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal hIJ hJK)).inv.app
            (orientationSheaf k (𝒜.regLocusSlice hJK)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
      (Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap)).inv.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))).obj
          (orientationSheaf k (𝒜.regLocusSlice hJK)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap)).map
        ((𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK)
          |>.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
        (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace K
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).chartedSpace
  exact (𝒜.isNormalCoordinate_regLocusSlice hIJ)
    |>.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph' k
      (𝒜.isLocalHomeomorph_regLocusSliceFootprint hJK)
      (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK) _
      (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph
      (𝒜.isLocalHomeomorph_regLocusSliceFootprintRestrict hIJ hJK)
      (𝒜.restrictPreimage_comp_regLocusSlicePreimageHomeomorph hIJ hJK)
      (𝒜.subtypeVal_comp_regLocusSlicePreimageHomeomorph hIJ hJK)

end TauCeti.ImplicitAtlasWithBoundary

end
