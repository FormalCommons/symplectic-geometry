/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.ZeroDim
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic

/-!
# The slice comparison on the slice of `X_I^reg` over itself

Let `𝒜` be an implicit atlas with boundary and `I` an index set. The slice `C_II` of `X_I^reg`
over itself is all of `X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_self`), its
footprint map `ψ_II` is the inclusion `i : C_II → X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint_self`), and its normal factor
`E_∅ = ∏_(α ∈ I∖I) E_α` is the zero space. This file computes the slice comparison
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` at `subset_refl I` through
canonical identifications only, with no slice charts
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso_self`):

* the identification `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of
  `Hom(k ⊗ o(E_∅), i^* o_(X_I^reg))` with `i^* o_(X_I^reg)`, given by
  `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o(E_∅) ≅ k`;
* the pullback along `i` of the inverse of `TopCat.Sheaf.pullbackIdIso`;
* the identification `TopCat.Sheaf.pullbackCompIsoOfEq` of `i^* (𝟙)^*` with `ψ_II^*`, for
  `i ≫ 𝟙 = ψ_II`.

No sign appears. The proof combines the computation of the slice isomorphism for a normal
coordinate valued in a space of dimension zero,
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_eq_of_finrank_eq_zero`, with the
composition and identity laws
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq` and
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_id`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary, where `ψ_II` is the identity) and 4.1.3 (the compatibility of
  the virtual orientation sheaf with the footprint maps `ψ_IJ`).
-/

public section

noncomputable section

open SymplecticGeometry CategoryTheory TopCat Module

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

/-- **The slice comparison on the slice of `X_I^reg` over itself.** With
`i : C_II → X_I^reg` the inclusion of the slice and `E_∅ = ∏_(α ∈ I∖I) E_α`, the isomorphism
`regLocusSliceNormalOrientationIso` at `subset_refl I` is

* the identification `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of
  `Hom(k ⊗ o(E_∅), i^* o_(X_I^reg))` with `i^* o_(X_I^reg)`, given by
  `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o(E_∅) ≅ k`,
* followed by the pullback along `i` of the inverse of `TopCat.Sheaf.pullbackIdIso` at
  `o_(X_I^reg)`,
* followed by `TopCat.Sheaf.pullbackCompIsoOfEq` at `o_(X_I^reg)`, for `i ≫ 𝟙 = ψ_II`
  (`regLocusSliceFootprint_self`). -/
theorem regLocusSliceNormalOrientationIso_self (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    𝒜.regLocusSliceNormalOrientationIso k (subset_refl I) =
      Sheaf.sheafComposeIhomIsoOfIsoUnit
          (baseChangeOrientationModuleIsoUnit ((α : (I \ I : Finset A)) → E α) k) _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))))).mapIso
          ((Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))).symm.app
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≪≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))))
          (g := 𝟙 (TopCat.of (𝒜.regLocus I)))
          (h := ofHom (𝒜.regLocusSliceFootprint (subset_refl I)))
          (by rw [regLocusSliceFootprint_self, Category.comp_id])).app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) := by
  let := 𝒜.regLocusChartedSpace I
  have hν := 𝒜.isNormalCoordinate_regLocusSlice (subset_refl I)
  let := hν.chartedSpace
  -- the normal factor `E_∅` is a product over the empty set `I ∖ I`
  have : Subsingleton ((α : (I \ I : Finset A)) → E α) :=
    ⟨fun _ _ ↦ funext fun α ↦ absurd α.property (by simp)⟩
  have hC : IsLocalHomeomorph (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))) :=
    hν.isOpen_of_subsingleton.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hid : IsLocalHomeomorph (ContinuousMap.id (𝒜.regLocus I)) :=
    (Homeomorph.refl _).isLocalHomeomorph
  refine Iso.ext ?_
  rw [regLocusSliceNormalOrientationIso_hom,
    hν.sliceOrientationSheafIso_eq_of_finrank_eq_zero k finrank_zero_of_subsingleton hC,
    Iso.trans_hom, Category.assoc,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k _ _ _ _ (ContinuousMap.id _) _ hC
      hid _ (by rw [regLocusSliceFootprint_self, ContinuousMap.id_comp]),
    orientationSheafPullbackIsoOfIsLocalHomeomorph_id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Iso.symm_hom,
    Functor.id_obj]

/-- The forward map of `regLocusSliceNormalOrientationIso` at `subset_refl I`, read from
`regLocusSliceNormalOrientationIso_self`. -/
theorem regLocusSliceNormalOrientationIso_self_hom (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    (𝒜.regLocusSliceNormalOrientationIso k (subset_refl I)).hom =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit
          (baseChangeOrientationModuleIsoUnit ((α : (I \ I : Finset A)) → E α) k) _).hom ≫
        (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))))).map
          ((Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))).inv.app
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))))
          (g := 𝟙 (TopCat.of (𝒜.regLocus I)))
          (h := ofHom (𝒜.regLocusSliceFootprint (subset_refl I)))
          (by rw [regLocusSliceFootprint_self, Category.comp_id])).hom.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) := by
  rw [regLocusSliceNormalOrientationIso_self]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]

end TauCeti.ImplicitAtlasWithBoundary

end
