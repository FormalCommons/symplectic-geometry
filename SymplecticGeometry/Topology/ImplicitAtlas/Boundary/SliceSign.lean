/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# The slice comparison and the boundary maps of the regular loci

Let `𝒜` be an implicit atlas with boundary (Pardon, Definition 3.2.1), `𝒜'` its boundary atlas
(Pardon, Definition 3.2.3) and `I ⊆ J`. On the slice `C = regLocusSlice h ⊆ X_J^reg` over
`X_I^reg`, the slice comparison `regLocusSliceNormalOrientationIso` identifies
`Hom(Λ, i^* o_(X_J^reg))`, with `Λ = k ⊗ o(E_(J∖I))` and `i : C → X_J^reg` the inclusion, with
the pullback `ψ^* o_(X_I^reg)` along the footprint map `ψ` of the slice. The boundary maps
`δ_I`, `δ_J` of the orientation sheaves of the regular loci (`regLocusOrientationSheafBoundaryMap`,
after Pardon, Definition A.6.2) should commute with these comparisons, for `𝒜` and for `𝒜'`, up
to the sign `(-1) ^ r` with `r = dim E_(J∖I)`; this is the sign of the boundary map of a product
with the normal factor `E_(J∖I)` written first (Pardon, Section 4.1).

This file names the two sides of that square, morphisms of sheaves of `k`-modules on `C` from
`Hom(Λ, i^* o_(X_J^reg))` to `ι_* ψ'^* o_(X'_I^reg)`, where `ι : C' → C` is the inclusion
`regLocusSliceBoundaryAtlasInclusion h` of the slice `C'` of `𝒜'` and `ψ'` its footprint map:

* `regLocusFootprintBoundarySliceOrientationSheafMap`: the slice comparison of `𝒜`, the
  pullback along `ψ` of `δ_I`, and the base change morphism
  (`TopCat.Sheaf.pullbackPushforwardBaseChange`) of the square `ψ' ≫ j_I = ι ≫ ψ`
  (`ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion`);
* `regLocusBoundarySliceOrientationSheafMap`: the twisted pullback along `i` of `δ_J`, the
  twisted base change morphism of the square `i' ≫ j_J = ι ≫ i` of the inclusions of the slices
  (`ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion`), the move of the twist
  past `ι_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`, as in
  `SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap`), and `ι_*` of the
  slice comparison of `𝒜'`.

The square says that the first is `(-1) ^ r` times the second. This file proves it where
`halfSpaceFunctionalOrZero (regLocusDim I) = 0`
(`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero`):
then `C'` is empty (`isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero`), so `ι_*` of any sheaf is a
zero object (`TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty`), and both sides vanish. The square
for every `I ⊆ J`,
`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`, is in
`Boundary/SliceOrientationSheaf.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TopologicalSpace Opposite
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The square of footprint maps of the slices, in `TopCat`: the footprint map of the slice of the
boundary atlas followed by `j_I` is the inclusion of the slices followed by the footprint map of
the slice of `𝒜` (`regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion`). -/
theorem ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h) ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) ≫
        TopCat.ofHom (𝒜.regLocusSliceFootprint h) := by
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion]

/-- The square of inclusions of the slices, in `TopCat`: the inclusion of the slice of the boundary
atlas into its regular locus at `J`, followed by `j_J`, is the inclusion of the slices followed by
that of the slice of `𝒜` into `X_J^reg`. -/
theorem ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    TopCat.ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)) ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion J) =
      TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) := by
  ext y
  simp

variable (k : Type w) [CommRing k]

/-- **The boundary map at `I` carried to the slice.** Let `I ⊆ J`, `C` and `C'` the slices of
`𝒜` and of its boundary atlas `𝒜'` over their regular loci at `I`, `i : C → X_J^reg` the
inclusion, `ι : C' → C` the inclusion of the slices, `ψ`, `ψ'` the footprint maps of `C` and
`C'`, and `Λ = k ⊗ o(E_(J∖I))`. This is the morphism of sheaves of `k`-modules on `C`, from
`Hom(Λ, i^* o_(X_J^reg))` to `ι_* ψ'^* o_(X'_I^reg)`, made of the slice comparison
`regLocusSliceNormalOrientationIso` of `𝒜`, the pullback along `ψ` of the boundary map `δ_I`
(`regLocusOrientationSheafBoundaryMap`), and the base change morphism of the square
`ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion`
(`regLocusFootprintBoundarySliceOrientationSheafMap_def`). -/
def regLocusFootprintBoundarySliceOrientationSheafMap {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint h))).map
      (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
    (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)).app
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))

/-- `regLocusFootprintBoundarySliceOrientationSheafMap` is the slice comparison of `𝒜`, followed
by the pullback along the footprint map of `δ_I` and the base change morphism of the square of
footprint maps. -/
theorem regLocusFootprintBoundarySliceOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusFootprintBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint h))).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)).app
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) :=
  (rfl)

/-- **The boundary map at `J` carried to the boundary of the slice.** With the notation of
`regLocusFootprintBoundarySliceOrientationSheafMap`, this is the morphism of sheaves of
`k`-modules on `C`, from `Hom(Λ, i^* o_(X_J^reg))` to `ι_* ψ'^* o_(X'_I^reg)`, made of the
twisted pullback `Hom(Λ, i^* δ_J)` of the boundary map `δ_J`
(`regLocusOrientationSheafBoundaryMap`), `Hom(Λ, -)` of the base change morphism of the square
`ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion`, the move of the twist past
`ι_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`), and `ι_*` of the slice comparison
`regLocusSliceNormalOrientationIso` of `𝒜'`
(`regLocusBoundarySliceOrientationSheafMap_def`). It carries no sign. -/
def regLocusBoundarySliceOrientationSheafMap {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).map
        (𝒜.regLocusOrientationSheafBoundaryMap k J)) ≫
    (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h)).app
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J)))) ≫
    (TopCat.Sheaf.pushforwardSheafComposeIso
      (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).obj
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J))))).hom ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso k h).hom

/-- `regLocusBoundarySliceOrientationSheafMap` is the twisted pullback of `δ_J`, followed by the
twisted base change morphism of the square of inclusions of the slices, the move of the twist
past `ι_*`, and `ι_*` of the slice comparison of the boundary atlas. -/
theorem regLocusBoundarySliceOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k J)) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h)).app
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J)))) ≫
        (TopCat.Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).obj
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J))))).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso k h).hom :=
  (rfl)

/-- **The slice comparison and the boundary maps of the regular loci, where `dim X_I^reg = 0`.**
Let `I ⊆ J` and `r = dim E_(J∖I)`. Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, the
morphism `regLocusFootprintBoundarySliceOrientationSheafMap`, made of the slice comparison of `𝒜`
and the boundary map `δ_I`, is `(-1) ^ r` times `regLocusBoundarySliceOrientationSheafMap`, made
of the boundary map `δ_J` and the slice comparison of the boundary atlas. In this case the slice
of the boundary atlas is empty, and both land in a zero object
(`TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty`). -/
theorem regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regLocusFootprintBoundarySliceOrientationSheafMap k h =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        𝒜.regLocusBoundarySliceOrientationSheafMap k h := by
  have := 𝒜.isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero h hf
  exact (TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty _ _).eq_of_tgt _ _

end TauCeti.ImplicitAtlasWithBoundary

end
