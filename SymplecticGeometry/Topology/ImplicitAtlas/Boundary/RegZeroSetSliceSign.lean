/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.SliceSign
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.SliceOrientationSheaf
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import TauCeti.CategoryTheory.Sites.Preadditive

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
zero sets by `regZeroSetOrientationSheafUntwistedBoundaryMap`, the map inside
`regZeroSetOrientationSheafBoundaryMap` before its twist. Both are morphisms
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
Section 4.1). This file proves it for every `I ⊆ J`
(`regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`), from the
same square on the slice `C = regLocusSlice h`
(`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`) and the two
equations below.

Both sides are pulled back from the slice `C = regLocusSlice h` by one map,
`regZeroSetSlicePullbackMap`. It carries a morphism on `C` to `W` by the pullback along the
inclusion `r : W → C`, between the outer factors of the slice comparisons of `𝒜` and `𝒜'`,
followed by the base change morphism of the square of `ι_W`, `r`, `r'` and `ι`. It is additive,
so a sign passes through it.

The side through `δ_I` on `W` is `regZeroSetSlicePullbackMap` of the side through `δ_I` on `C`,
`regLocusFootprintBoundarySliceOrientationSheafMap` of `Boundary/SliceSign.lean`
(`regZeroSetFootprintBoundarySliceOrientationSheafMap_eq_pullback_map`). The proof moves `δ_I`
past the identifications of iterated pullbacks by naturality, and compares the two ways of
pasting base change morphisms through the cube of footprint maps and inclusions
(`TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq`).

The side through `δ_J` on `W` is, in the same way, `regZeroSetSlicePullbackMap` of
`regLocusBoundarySliceOrientationSheafMap`, the side through `δ_J` on `C`
(`regZeroSetBoundarySliceOrientationSheafMap_eq_pullback_map`). Here the twist by `Λ` sits
between `δ_J` and the base change morphisms, so the proof first moves it out of the way: past
`r^*` by the naturality of `TopCat.Sheaf.pullbackSheafComposeIso`, past `ι_W_*` by that of
`TopCat.Sheaf.pushforwardSheafComposeIso`, and past the base change morphism of the square of
`ι_W`, `r`, `r'` and `ι` by
`pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app`, in the namespace
`TopCat.Sheaf`.
What is left is the same comparison of two pastings through the cube of inclusions.

The same square holds, with the same sign, for the isomorphism `regZeroSetSliceOrientationIso`
of the sheaves twisted by `k ⊗ o(E_J)` and `k ⊗ o(E_I)` and the raw boundary maps
`regZeroSetOrientationSheafBoundaryMap` at `I` and at `J`
(`regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap`). That
isomorphism is the twist by the Koszul splitting of `k ⊗ o(E_J)`, the currying, and the slice
comparison inside the twist by `k ⊗ o(E_I)`. The splitting and the currying do not depend on the
atlas, and the raw boundary maps are the identity on the twist, so they pass through by
naturality (`TopCat.Sheaf.sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom`,
`TopCat.Sheaf.sheafComposeIhomTensorIso_hom_app_comp_pushforwardSheafComposeIso_hom`), and the
sign is that of the square above, twisted by `k ⊗ o(E_I)`. On the stalks at the points `ι_W z'` of
the image of `W'`, with the base change morphisms evaluated by
`TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`, it reads as an equation of maps
of stalks, in the form used to compare sections on germs
(`regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap_stalk`).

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
@[elementwise nosimp]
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
@[elementwise nosimp]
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
@[elementwise nosimp]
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
of the boundary map `δ_I` (`regZeroSetOrientationSheafUntwistedBoundaryMap`), and the base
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
  (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))).map
      (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
    (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)).app
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)

/-- `regZeroSetFootprintBoundarySliceOrientationSheafMap` is the slice comparison of `𝒜`, followed
by the pullback along the footprint map of the untwisted raw boundary map on `Z_I` and the base
change morphism of the square of footprint maps. -/
theorem regZeroSetFootprintBoundarySliceOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetFootprintBoundarySliceOrientationSheafMap k h =
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))).map
          (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)).app
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I) :=
  (rfl)

/-- **The boundary map at `J` carried to the boundary of the part `W_IJ`.** With the notation of
`regZeroSetFootprintBoundarySliceOrientationSheafMap`, and `w' : W' → Z'_J` the inclusion, this is
the morphism of sheaves of `k`-modules on `W`, from `Hom(Λ, w^* 𝓕_J)` to `ι_W_* ψ'^* 𝓕'_I`, made
of `Hom(Λ, w^* -)` of the restriction to `Z_J` of the boundary map `δ_J`
(`regZeroSetOrientationSheafUntwistedBoundaryMap`), `Hom(Λ, -)` of the base change morphism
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
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
        (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k J)) ≫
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
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
            (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k J)) ≫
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

/-! ### Carrying a morphism on the slice to the part `W_IJ` -/

/-- **A morphism on the slice carried to the part `W_IJ`.** With the notation of
`regZeroSetFootprintBoundarySliceOrientationSheafMap`, let `C` and `C'` be the slices of `𝒜` and
`𝒜'` over their regular loci at `I`, `r : W → C`, `r' : W' → C'` and `ι : C' → C` the inclusions,
`i : C → X_J^reg` the inclusion and `ψ_C'` the footprint map of `C'`. This carries a morphism
`f` of sheaves of `k`-modules on `C`, from `Hom(Λ, i^* o_(X_J^reg))` to
`ι_* ψ_C'^* o_(X'_I^reg)`, to the morphism on `W`, from `Hom(Λ, w^* 𝓕_J)` to
`ι_W_* ψ'^* 𝓕'_I`, that is the composite of

* the first two factors of `regZeroSetSliceNormalOrientationIso_def`, which identify
  `Hom(Λ, w^* 𝓕_J)` with `r^* Hom(Λ, i^* o_(X_J^reg))`;
* `r^* f`;
* the base change morphism of the square `r' ≫ ι = ι_W ≫ r`
  (`ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion`);
* `ι_W_*` of the last two factors of `regZeroSetSliceNormalOrientationIso_def` for `𝒜'`, which
  identify `r'^* ψ_C'^* o_(X'_I^reg)` with `ψ'^* 𝓕'_I`

(`regZeroSetSlicePullbackMap_def`). It is additive in `f`, so it carries sums and integer
multiples to sums and the same multiples (`map_add`, `map_zsmul`). -/
def regZeroSetSlicePullbackMap {I J : Finset A} (h : I ⊆ J) :
    (letI := 𝒜.regLocusChartedSpace J;
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I;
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
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))))) →+
    ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  AddMonoidHom.mk' (fun f ↦
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).hom.app _ ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (TopCat.ofHom (𝒜.regZeroSetSliceInclusion h))).inv.app _ ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regZeroSetSliceInclusion h))).map
        f ≫
      (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion h).symm).app
        _ ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).hom.app
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_regZeroSetSliceFootprint_comp
              h)).inv.app _))
    (fun f g ↦ by simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])

/-- `regZeroSetSlicePullbackMap` is the composite of the outer factors of the slice comparisons,
`r^*` of the given morphism, and the base change morphism of the square of `ι_W`, `r`, `r'` and
`ι`. -/
theorem regZeroSetSlicePullbackMap_def {I J : Finset A} (h : I ⊆ J)
    (f : letI := 𝒜.regLocusChartedSpace J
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
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))))) :
    𝒜.regZeroSetSlicePullbackMap k h f =
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).hom.app _ ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (TopCat.ofHom (𝒜.regZeroSetSliceInclusion h))).inv.app _ ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regZeroSetSliceInclusion h))).map
          f ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion h).symm).app
          _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).map
          ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).hom.app
              (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_regZeroSetSliceFootprint_comp
                h)).inv.app _) :=
  (rfl)

/-! ### The side through `δ_I` as a pullback from the slice -/

/-- **The side through `δ_I` on `W_IJ` is the pullback of the one on the slice.** With the
notation of `regZeroSetSlicePullbackMap`, `regZeroSetFootprintBoundarySliceOrientationSheafMap`
is `regZeroSetSlicePullbackMap` of `regLocusFootprintBoundarySliceOrientationSheafMap`, the side
through `δ_I` on the slice `C`. -/
theorem regZeroSetFootprintBoundarySliceOrientationSheafMap_eq_pullback_map {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetFootprintBoundarySliceOrientationSheafMap k h =
      𝒜.regZeroSetSlicePullbackMap k h
        (𝒜.regLocusFootprintBoundarySliceOrientationSheafMap k h) := by
  rw [regZeroSetSlicePullbackMap_def, regZeroSetFootprintBoundarySliceOrientationSheafMap_def,
    regLocusFootprintBoundarySliceOrientationSheafMap_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetOrientationSheafUntwistedBoundaryMap_def]
  dsimp only [regZeroSetOrientationSheaf, Functor.comp_obj]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  have cube := fun G ↦ TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq
    (ModuleCat.{w} k)
    (𝒜.ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion h).symm
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)
    (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
    (𝒜.ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_regZeroSetSliceFootprint_comp h) G
  simp only [Functor.map_comp] at cube
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
    ← TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc, cube]

/-! ### The side through `δ_J` as a pullback from the slice -/

/-- **The side through `δ_J` on `W_IJ` is the pullback of the one on the slice.** With the
notation of `regZeroSetSlicePullbackMap`, `regZeroSetBoundarySliceOrientationSheafMap` is
`regZeroSetSlicePullbackMap` of `regLocusBoundarySliceOrientationSheafMap`, the side through
`δ_J` on the slice `C`. -/
theorem regZeroSetBoundarySliceOrientationSheafMap_eq_pullback_map {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetBoundarySliceOrientationSheafMap k h =
      𝒜.regZeroSetSlicePullbackMap k h (𝒜.regLocusBoundarySliceOrientationSheafMap k h) := by
  rw [regZeroSetSlicePullbackMap_def, regZeroSetBoundarySliceOrientationSheafMap_def,
    regLocusBoundarySliceOrientationSheafMap_def,
    regZeroSetSliceNormalOrientationIso_def,
    regZeroSetOrientationSheafUntwistedBoundaryMap_def]
  dsimp only [regZeroSetOrientationSheaf, Functor.comp_obj]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  -- move `r^*` of `ι_*` of the slice comparison of `𝒜'` past the base change morphism
  have bc := (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
    (𝒜.ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion h).symm).naturality
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso k h).hom
  simp only [Functor.comp_map] at bc
  rw [reassoc_of% bc, TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app_assoc,
    ← TopCat.Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    ← TopCat.Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 2
  -- move `δ_J` to the front of the right side, past the identifications of iterated pullbacks
  simp only [Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
    ← TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  congr 1
  -- the two pastings of base change squares through the cube of inclusions
  have cube := TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq (ModuleCat.{w} k)
    (𝒜.ofHom_regZeroSetSliceBoundaryAtlasInclusion_comp_regZeroSetSliceInclusion h).symm
    (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion h)
    (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion J)
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetSlice_comp h)
    (letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J;
      orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim J)))
  rw [← cancel_epi ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).inv.app _),
    ← cancel_epi ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).hom.app _),
    reassoc_of% cube]
  simp [← Functor.map_comp]

/-! ### The sign -/

/-- **The slice comparison over the regular zeros and the boundary maps.** Let `I ⊆ J` and
`r = dim E_(J∖I)`. On the part `W = regZeroSetSlice h` of the regular zero set at `J`, the
morphism `regZeroSetFootprintBoundarySliceOrientationSheafMap`, made of the slice comparison
`regZeroSetSliceNormalOrientationIso` of `𝒜` and the boundary map `δ_I`, is `(-1) ^ r` times
`regZeroSetBoundarySliceOrientationSheafMap`, made of the boundary map `δ_J` and the slice
comparison of the boundary atlas `𝒜'`.

Both sides are `regZeroSetSlicePullbackMap` of the corresponding sides on the slice
`C = regLocusSlice h` (`regZeroSetFootprintBoundarySliceOrientationSheafMap_eq_pullback_map` and
`regZeroSetBoundarySliceOrientationSheafMap_eq_pullback_map`), and on `C` the two sides differ by
`(-1) ^ r` (`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`).
The sign passes through `regZeroSetSlicePullbackMap`, which is additive. -/
theorem regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetFootprintBoundarySliceOrientationSheafMap k h =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        𝒜.regZeroSetBoundarySliceOrientationSheafMap k h := by
  rw [regZeroSetFootprintBoundarySliceOrientationSheafMap_eq_pullback_map,
    regZeroSetBoundarySliceOrientationSheafMap_eq_pullback_map,
    regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap, map_zsmul]

/-! ### The sign for the twisted slice comparison -/

/-- **The twisted slice comparison over the regular zeros and the raw boundary maps.** Let
`I ⊆ J` and `r = dim E_(J∖I)`. On the part `W = regZeroSetSlice h` of the regular zero set at
`J`, write `𝓕_I` for the twist `Hom(k ⊗ o(E_I), regZeroSetOrientationSheaf k I)` on `Z_I` and
`𝓕'_I` for that of the boundary atlas `𝒜'`. Then the isomorphism
`regZeroSetSliceOrientationIso` `w^* 𝓕_J ≅ ψ^* 𝓕_I` of `𝒜`, followed by the pullback along `ψ`
of the raw boundary map `regZeroSetOrientationSheafBoundaryMap` at `I` and the base change
morphism of the square `ψ' ≫ j'_I = ι_W ≫ ψ`, is `(-1) ^ r` times the pullback along `w` of the
raw boundary map at `J`, followed by the base change morphism of the square
`w' ≫ j'_J = ι_W ≫ w` and by `ι_W_*` of `regZeroSetSliceOrientationIso` of `𝒜'`. Both sides are
morphisms of sheaves of `k`-modules on `W`, from `w^* 𝓕_J` to `ι_W_* ψ'^* 𝓕'_I`.

The Koszul splitting of `k ⊗ o(E_J)` and the currying inside `regZeroSetSliceOrientationIso`
(`regZeroSetSliceOrientationIso_hom`) are the same for `𝒜` and `𝒜'`, and the raw boundary maps
are the identity on the twist, so both pass through the boundary maps and the base change
morphisms by naturality. What is left is the twist by `k ⊗ o(E_I)` of
`regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`, which gives
the sign. -/
theorem regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))).map
          (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion h)).app
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
            (𝒜.regZeroSetOrientationSheafBoundaryMap k J) ≫
          (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion h)).app
            ((sheafCompose _
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h))).map
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceOrientationIso
              k h).hom) := by
  -- the twist by `k ⊗ o(E_I)` of the square on `W` without twists, which carries the sign
  have key := congrArg (sheafCompose _
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
    (𝒜.regZeroSetSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap k h)
  rw [Functor.map_zsmul, regZeroSetFootprintBoundarySliceOrientationSheafMap_def,
    regZeroSetBoundarySliceOrientationSheafMap_def] at key
  simp only [Functor.map_comp] at key
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    regZeroSetOrientationSheafBoundaryMap_def, regZeroSetOrientationSheafBoundaryMap_def]
  simp only [Functor.map_comp, Category.assoc,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom]
  -- on the left, move the boundary map at `I` and the base change morphism inside the twist,
  -- where `key` applies; the sign then comes out of both sides
  rw [TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app,
    reassoc_of% key]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine congrArg (HSMul.hSMul _) ?_
  simp only [Category.assoc]
  -- move the boundary map at `J` and the base change morphism out of the twists, to the front
  rw [TopCat.Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    ← Sheaf.sheafComposeIhomTensorIso_hom_naturality_assoc,
    ← Sheaf.sheafComposeIhomTensorIso_hom_naturality_assoc,
    ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc,
    ← TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  -- the splitting and the currying pass through `ι_W_*`, and the base change morphism through
  -- the twist by `k ⊗ o(E_J)`
  open TopCat.Sheaf in
  rw [sheafComposeIhomTensorIso_hom_app_comp_pushforwardSheafComposeIso_hom_assoc,
    sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom_assoc,
    sheafCompose_map_pullbackPushforwardBaseChange_app_comp_pushforwardSheafComposeIso_hom_assoc,
    Iso.hom_inv_id_app_assoc]

/-! ### The sign for the twisted slice comparison on stalks -/

/-- **The twisted slice comparison and the raw boundary maps on stalks.** With the notation of
`regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap`, let `z'` be a
point of the part `W'` of the boundary atlas `𝒜'` and `x = ι_W z'` its image in `W`. On the stalk
of `w^* 𝓕_J` at `x`, the map of `regZeroSetSliceOrientationIso` of `𝒜`, followed by the map of the
raw boundary map at `I` on the stalks at `ψ x = j'_I (ψ' z')`, moved to the stalk of `𝓕'_I` at
`ψ' z'`, is `(-1) ^ r` times the map of the raw boundary map at `J` on the stalks at
`w x = j'_J (w' z')`, moved to the stalk of `𝓕'_J` at `w' z'`, followed by the map of
`regZeroSetSliceOrientationIso` of `𝒜'` on the stalks at `z'`. The stalks of the pullbacks are
those of the sheaves at the images of the points, through Tau Ceti's
`TopCat.Sheaf.stalkPullbackIso`; those of the pushforwards map to the stalks at the points by
`TopCat.Presheaf.stalkPushforward`, after the identifications `TopCat.Presheaf.stalkSpecializes`
of the stalks at equal points. -/
theorem regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap_stalk
    {I J : Finset A} (h : I ⊆ J)
    (z' : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)) :
    (TopCat.Presheaf.stalkFunctor _
        (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')).map
        (𝒜.regZeroSetSliceOrientationIso k h).hom.hom ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (𝒜.regZeroSetSliceFootprint h))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I))
        (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')).inv ≫
      (TopCat.Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I).hom ≫
      TopCat.Presheaf.stalkSpecializes _ (specializes_of_eq
        (𝒜.ofHom_regZeroSetSliceFootprint_comp_regZeroSetBoundaryAtlasInclusion_apply h z')) ≫
      TopCat.Presheaf.stalkPushforward _ _ _ _ =
    (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
      ((TopCat.Sheaf.stalkPullbackIso _
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k J))
          (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')).inv ≫
        (TopCat.Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetOrientationSheafBoundaryMap k J).hom ≫
        TopCat.Presheaf.stalkSpecializes _ (specializes_of_eq
          (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion_apply h
            z')) ≫
        TopCat.Presheaf.stalkPushforward _ _ _ _ ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h)))
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) z').hom ≫
        (TopCat.Presheaf.stalkFunctor _ z').map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceOrientationIso k h).hom.hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))
          z').inv) := by
  -- instance search does not find the additivity of the stalk functor here, so name it
  have := TopCat.instAdditivePresheafStalkFunctor (C := ModuleCat.{w} k)
    (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')
  -- the sheaf form, on the stalks at `x = ι_W z'`, carried to the stalk of `𝓕'_I` at `ψ' z'`
  have key := congrArg (fun φ ↦
    (sheafToPresheaf _ _ ⋙ TopCat.Presheaf.stalkFunctor _
        (TopCat.ofHom (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) z')).map φ ≫
      TopCat.Presheaf.stalkPushforward _ _ _ z' ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I))
        z').inv)
    (𝒜.regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap k h)
  simp only [Functor.map_zsmul, Functor.map_comp, Preadditive.zsmul_comp, Category.assoc] at key
  simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_obj] at key
  rw [TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app,
    TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc] at key
  refine key.trans (congrArg _ ?_)
  -- the base change morphism of the square `w' ≫ j'_J = ι_W ≫ w` on the stalks at `x`
  have hb := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{w} k)
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetBoundaryAtlasInclusion h)
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k J)) z'
  -- the stalks in `hb` are written both as `stalk` and through `stalkFunctor`, which agree
  -- only after unfolding, so `simp` cannot reassociate it: the steps are applied as terms
  replace hb := ((Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans hb)).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))
  rw [← TopCat.Sheaf.stalkPullbackIso_inv_naturality_assoc]
  refine whisker_eq _ ?_
  -- move `ι_W_*` of the slice comparison of `𝒜'` past `stalkPushforward`, then use `hb`
  refine (whisker_eq _ (TopCat.Presheaf.stalkPushforward_naturality_assoc _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker hb _).trans ?_)
  exact (Category.assoc _ _ _).trans (whisker_eq _
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))))

end TauCeti.ImplicitAtlasWithBoundary

end
