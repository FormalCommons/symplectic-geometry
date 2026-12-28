/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Topology.Sheaves.Pushforward

/-!
# The slice comparison over the regular zeros and the boundary maps

Let `𝒜` be an implicit atlas with boundary (Pardon, Definition 3.2.1), `𝒜'` its boundary atlas
(Pardon, Definition 3.2.3) and `I ⊆ J`. Write `W = regZeroSetSlice h ⊆ Z_J` for the part of the
regular zero set `Z_J` over `X_I^reg`, `w : W → Z_J` for its inclusion,
`ψ = regZeroSetSliceFootprint h : W → Z_I` for its footprint map, `W'`, `w'`, `ψ'` for the same
objects of `𝒜'`, and `ι_W = regZeroSetSliceBoundaryAtlasInclusion h : W' → W`. With
`𝓕_I = regZeroSetOrientationSheaf k I` and `Λ = k ⊗ o(E_(J∖I))`, the slice comparison
`regZeroSetSliceNormalOrientationIso` identifies `Hom(Λ, w^* 𝓕_J)` with `ψ^* 𝓕_I`.

This file is the analogue on `W` of `Boundary/SliceSign.lean`, which works on the slice
`regLocusSlice h ⊆ X_J^reg`. It names the two sides of the square of the slice comparisons of `𝒜`
and `𝒜'` with the boundary maps `δ_I`, `δ_J` of the orientation sheaves of the regular loci
(`regLocusOrientationSheafBoundaryMap`, after Pardon, Definition A.6.2), restricted to the regular
zero sets as in `regZeroSetOrientationSheafBoundaryMap` but without its twist. Both are morphisms
of sheaves of `k`-modules on `W` from `Hom(Λ, w^* 𝓕_J)` to `ι_W_* ψ'^* 𝓕'_I`:

* `regZeroSetFootprintBoundarySliceOrientationSheafMap`: the slice comparison of `𝒜`, `ψ^*` of
  the restriction of `δ_I` to `Z_I`, and the base change morphism of the square
  `ψ' ≫ j'_I = ι_W ≫ ψ` (`ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion`);
* `regZeroSetBoundarySliceOrientationSheafMap`: `Hom(Λ, w^* -)` of the restriction of `δ_J` to
  `Z_J`, `Hom(Λ, -)` of the base change morphism of the square `w' ≫ j'_J = ι_W ≫ w`
  (`ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion`), the move of the twist
  past `ι_W_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`), and `ι_W_*` of the slice comparison
  of `𝒜'`.

The square says that the first is `(-1) ^ r` times the second, with `r = dim E_(J∖I)`, the sign of
the boundary of a product whose first factor is the normal factor `E_(J∖I)` (Pardon,
Section 4.1). This file proves it where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`
(`regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero`):
then `W'` is empty, so `ι_W_*` of any sheaf is a zero object, as in
`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero`.

It also gives the squares of continuous maps among `W`, `W'` and the slices in `TopCat`, among
them `ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion`, the square of
`ι_W` with the inclusions of `W` and `W'` into the slices.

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

/-! ### The squares in `TopCat` -/

/-- The square of footprint maps of the parts `W_IJ`, in `TopCat`: the footprint map of the part
of the boundary atlas followed by `j'_I` is the inclusion `ι_W` of the parts followed by the
footprint map of the part of `𝒜`
(`regZeroSetSliceFootprint_comp_regZeroSetSliceBoundaryAtlasInclusion`). -/
theorem ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h) ≫
        TopCat.ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) =
      TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) ≫
        TopCat.ofHom (𝒜.regZeroSetSliceFootprint h) := by
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    regZeroSetSliceFootprint_comp_regZeroSetSliceBoundaryAtlasInclusion]

/-- The square of inclusions of the parts `W_IJ` into the regular zero sets, in `TopCat`: the
inclusion `w'` of the part of the boundary atlas into its regular zero set at `J`, followed by
`j'_J`, is the inclusion `ι_W` of the parts followed by the inclusion `w` of the part of `𝒜`. -/
theorem ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    TopCat.ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)) ≫
        TopCat.ofHom (𝒜.regZeroSetBoundaryAtlasInclusion J) =
      TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) := by
  ext z
  simp

/-- The square of the inclusions of the parts `W_IJ` into the slices, in `TopCat`: the inclusion
`ι_W` of the parts followed by the inclusion of the part of `𝒜` into its slice is the inclusion of
the part of the boundary atlas into its slice followed by the inclusion of the slices
(`regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion`). -/
theorem ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion {I J : Finset A}
    (h : I ⊆ J) :
    TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) ≫
        TopCat.ofHom (𝒜.regZeroSetSliceInclusion h) =
      TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceInclusion h) ≫
        TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion]

/-! ### The two sides of the square -/

variable (k : Type w) [CommRing k]

/-- **The boundary map at `I` carried to the part `W_IJ`.** Let `I ⊆ J`, `W` and `W'` the parts
of the regular zero sets at `J` of `𝒜` and of its boundary atlas `𝒜'` over their regular loci at
`I`, `w : W → Z_J` the inclusion, `ι_W : W' → W` the inclusion of the parts, `ψ`, `ψ'` the
footprint maps of `W` and `W'`, `𝓕_I = regZeroSetOrientationSheaf k I` and
`Λ = k ⊗ o(E_(J∖I))`. This is the morphism of sheaves of `k`-modules on `W`, from
`Hom(Λ, w^* 𝓕_J)` to `ι_W_* ψ'^* 𝓕'_I`, made of the slice comparison
`regZeroSetSliceNormalOrientationIso` of `𝒜`, the pullback along `ψ` of the restriction to `Z_I`
of the boundary map `δ_I` (`regLocusOrientationSheafBoundaryMap`, followed by the base change
morphism of the square `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`), and the base
change morphism of the square
`ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion`
(`regZeroSetFootprintBoundarySliceOrientationSheafMap_def`). -/
def regZeroSetFootprintBoundarySliceOrientationSheafMap {I J : Finset A} (h : I ⊆ J) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≫
    (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)).app
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)

/-- `regZeroSetFootprintBoundarySliceOrientationSheafMap` is the slice comparison of `𝒜`, followed
by the pullback along the footprint map of the restriction of `δ_I` to `Z_I` and the base change
morphism of the square of footprint maps. -/
theorem regZeroSetFootprintBoundarySliceOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetFootprintBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
              (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
            (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
              (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app
              (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)).app
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I) :=
  (rfl)

/-- **The boundary map at `J` carried to the boundary of the part `W_IJ`.** With the notation of
`regZeroSetFootprintBoundarySliceOrientationSheafMap`, and `w' : W' → Z'_J` the inclusion, this is
the morphism of sheaves of `k`-modules on `W`, from `Hom(Λ, w^* 𝓕_J)` to `ι_W_* ψ'^* 𝓕'_I`, made
of `Hom(Λ, w^* -)` of the restriction to `Z_J` of the boundary map `δ_J`
(`regLocusOrientationSheafBoundaryMap`, followed by the base change morphism of the square
`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`), `Hom(Λ, -)` of the base change morphism
of the square `ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion`, the move
of the twist past `ι_W_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`), and `ι_W_*` of the slice
comparison `regZeroSetSliceNormalOrientationIso` of `𝒜'`
(`regZeroSetBoundarySliceOrientationSheafMap_def`). It carries no sign. -/
def regZeroSetBoundarySliceOrientationSheafMap {I J : Finset A} (h : I ⊆ J) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k J) ≫
          (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion J)).app
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J))))) ≫
    (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion h)).app
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) ≫
    (TopCat.Sheaf.pushforwardSheafComposeIso
      (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J))).hom ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).map
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceNormalOrientationIso k h).hom

/-- `regZeroSetBoundarySliceOrientationSheafMap` is the twisted pullback of the restriction of
`δ_J` to `Z_J`, followed by the twisted base change morphism of the square of inclusions of the
parts `W_IJ`, the move of the twist past `ι_W_*`, and `ι_W_*` of the slice comparison of the
boundary atlas. -/
theorem regZeroSetBoundarySliceOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))).map
                (𝒜.regLocusOrientationSheafBoundaryMap k J) ≫
              (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
                (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion J)).app
                (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf
                    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J))))) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion h)).app
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) ≫
        (TopCat.Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J))).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceNormalOrientationIso
            k h).hom :=
  (rfl)

/-- **The slice comparison over the regular zeros and the boundary maps, where
`dim X_I^reg = 0`.** Let `I ⊆ J` and `r = dim E_(J∖I)`. Where
`halfSpaceFunctionalOrZero (regLocusDim I) = 0`, the morphism
`regZeroSetFootprintBoundarySliceOrientationSheafMap`, made of the slice comparison of `𝒜` and
the boundary map `δ_I`, is `(-1) ^ r` times `regZeroSetBoundarySliceOrientationSheafMap`, made of
the boundary map `δ_J` and the slice comparison of the boundary atlas. In this case the part
`W'` of the boundary atlas is empty (`isEmpty_regZeroSetSlice_boundaryAtlas_of_eq_zero`), and
both land in a zero object (`TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty`). -/
theorem regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap_of_eq_zero
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regZeroSetFootprintBoundarySliceOrientationSheafMap k h =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        𝒜.regZeroSetBoundarySliceOrientationSheafMap k h := by
  have := 𝒜.isEmpty_regZeroSetSlice_boundaryAtlas_of_eq_zero h hf
  exact (TopCat.Sheaf.isZero_pushforward_obj_of_isEmpty _ _).eq_of_tgt _ _

end TauCeti.ImplicitAtlasWithBoundary

end
