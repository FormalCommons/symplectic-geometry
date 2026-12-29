/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Shrinking
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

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

The proof unfolds the isomorphisms (`regZeroSetSliceOrientationIso_hom`,
`regZeroSetTwistedOrientationIso_def`) and applies the general transport lemma
`TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Transport`). Its first hypothesis is the
compatibility of the slice comparisons with the shrinking,
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`
(`SliceNormalOrientation/Shrinking.lean`). The orientation lines of `E_I`, `E_J` and `E_(J∖I)`
and their splittings are the same for `𝒜'` and `𝒜`, so the second hypothesis holds with identity
changes of the twisting lines. The proof is that of
`pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.SliceOrientation`), which does the
same for the summands of a union of atlases.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (shrinkings).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry MonoidalClosed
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
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, regZeroSetTwistedOrientationIso_def,
    regZeroSetTwistedOrientationIso_def, regZeroSetTwistedOrientationPullbackIso_def,
    regZeroSetTwistedOrientationPullbackIso_def, ← regZeroSetOrientationIso_def,
    ← regZeroSetOrientationIso_def]
  have key := Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport
      (S.ofHom_subtypeVal_comp_regZeroSetMap h).symm
      (S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
      (S.regZeroSetOrientationIso k J).symm (S.regZeroSetOrientationIso k I).symm
      (𝟙 _) (𝟙 _) (𝟙 _) (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom
      (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom
      (by simpa only [Iso.symm_inv, sheafCompose_id, NatTrans.id_app, Category.id_comp] using hΦ)
      (by simp only [sheafCompose_id, NatTrans.id_app, Category.id_comp,
        CategoryTheory.Functor.map_id])
  simp only [Iso.symm_hom, sheafCompose_id, NatTrans.id_app, Category.id_comp,
    Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc] at key ⊢
  exact key

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
