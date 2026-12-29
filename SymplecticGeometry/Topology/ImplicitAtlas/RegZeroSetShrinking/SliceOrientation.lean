/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Shrinking

/-!
# The twisted orientation sheaves on the slices of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases with boundary. For finite `I ⊆ J`,
write `W'` and `W` for the regular zeros `regZeroSetSlice h` of the slices of `𝒜'` and `𝒜`, and
`g_W : W' → W` for the map `S.regZeroSetSliceMap h`. With `𝓖_X` the twisted orientation sheaf
`Hom(k ⊗ o(E_X), 𝓕_X)` on the regular zero set `Z_X`, `regZeroSetSliceOrientationIso` is an
isomorphism `𝓖_J|_(W_IJ) ≅ ψ_IJ^* 𝓖_I`, and `S.regZeroSetTwistedOrientationIso` compares the
pullbacks along `j_X : Z'_X → Z_X` of the sheaves `𝓖_X` of `𝒜` with the sheaves `𝓖'_X` of `𝒜'`.

This file proves that the two commute, in the namespace
`TauCeti.ImplicitAtlasWithBoundary.Shrinking`:
`pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`. Around the
commutative squares of `RegZeroSetShrinking/Basic.lean` for the inclusions of the slices
(`ofHom_subtypeVal_comp_regZeroSetMap`) and for the footprint maps
(`ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint`), the inverse comparison at `J`
followed by `g_W^*` of the isomorphism of `𝒜` is the isomorphism of `𝒜'` followed by the inverse
comparison at `I`. It has the form of the field
`pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso` of
`TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData`.

It is the case of the general statement for the open embeddings `regLocusMap` and
`regZeroSetMap`, `TauCeti.ImplicitAtlasWithBoundary`
`.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback`), as
`regZeroSetTwistedOrientationIso` is `regZeroSetTwistedOrientationPullbackIso` along them. Its
hypothesis is the compatibility of the untwisted slice comparisons with the shrinking,
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`
(`SliceNormalOrientation/Shrinking.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (shrinkings).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

variable {A : Type w} [DecidableEq A]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)
  (k : Type w) [CommRing k]

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with a
shrinking.** For finite `I ⊆ J`, let `W'` and `W` be the regular zeros of the slices of `𝒜'` and
`𝒜`, `g_W : W' → W` the map `regZeroSetSliceMap`, `w`, `w'` the inclusions of `W`, `W'` in the
regular zero sets and `ψ`, `ψ'` their footprint maps. Write `R_X` for the comparison
`regZeroSetTwistedOrientationIso` at `X`, from the pullback along `j_X : Z'_X → Z_X` of the
twisted orientation sheaf of `𝒜` to that of `𝒜'`. Two morphisms from `w'^*` of the twisted sheaf
of `𝒜'` at `J` to `ψ'^* j_I^*` of the twisted sheaf of `𝒜` at `I` agree:

* `w'^*` of the inverse of `R_J`, then the identification `w'^* j_J^* ≅ g_W^* w^*` of
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the inclusions
  (`ofHom_subtypeVal_comp_regZeroSetMap`), then `g_W^*` of `regZeroSetSliceOrientationIso` of
  `𝒜`, then the identification `g_W^* ψ^* ≅ ψ'^* j_I^*` for the square of the footprint maps
  (`ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint`);
* `regZeroSetSliceOrientationIso` of `𝒜'`, then `ψ'^*` of the inverse of `R_I`. -/
theorem pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
        (S.regZeroSetTwistedOrientationIso k J).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (S.ofHom_subtypeVal_comp_regZeroSetMap h).symm).inv.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetSliceMap h))).map
        (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) =
    (𝒜'.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (S.regZeroSetTwistedOrientationIso k I).inv := by
  have hΦ := S.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso
    k h
  rw [regZeroSetOrientationIso_def, regZeroSetOrientationIso_def] at hΦ
  rw [regZeroSetTwistedOrientationIso_def, regZeroSetTwistedOrientationIso_def]
  exact
    𝒜'.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso
      𝒜 k h _ _ _ _ (S.ofHom_subtypeVal_comp_regLocusMap I) (S.ofHom_subtypeVal_comp_regLocusMap J)
      (S.ofHom_subtypeVal_comp_regZeroSetMap h).symm
      (S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h) hΦ

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
