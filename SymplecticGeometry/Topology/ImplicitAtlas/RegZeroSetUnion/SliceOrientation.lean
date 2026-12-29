/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Orientation
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Union
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# The twisted orientation sheaves on the slices of a union of atlases

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union. For finite `I ⊆ J`, write `W` for the regular zeros
`regZeroSetSlice h` of the slice of the union, `W₁` for those of the slice of `𝒜₁`, and
`j_W : W₁ → W` for the inclusion `regZeroSetSliceInl`. With `𝓖_X` the twisted orientation sheaf
`Hom(k ⊗ o(E_X), 𝓕_X)` on the regular zero set `Z_X`, `regZeroSetSliceOrientationIso` is an
isomorphism `𝓖_J|_(W_IJ) ≅ ψ_IJ^* 𝓖_I`, and `regZeroSetInlTwistedOrientationIso` compares the
pullbacks along `Z₁_X → Z_X` of the sheaves `𝓖_X` of the union with the sheaves `𝓖₁_X` of `𝒜₁`.

This file proves that the two commute, in the namespace `TauCeti.ImplicitAtlasWithBoundary`:
`pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`, and
the same for `𝒜₂` and `Sum.inr`,
`pullback_map_regZeroSetInrTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`.
Around the commutative squares of `RegZeroSetUnion/Basic.lean` for the inclusions of the slices
and for the footprint maps, the inverse comparison at `J` followed by `j_W^*` of the isomorphism of
the union is the isomorphism of `𝒜₁` followed by the inverse comparison at `I`.

The proof unfolds the isomorphisms (`regZeroSetSliceOrientationIso_hom`,
`regZeroSetInlTwistedOrientationIso_def`) and applies the general transport lemma
`TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Transport`). Its first hypothesis is the
compatibility of the slice comparisons with the union,
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInlOrientationIso`. The
orientation lines of `E_I`, `E_J` and `E_(J∖I)` and their splittings are the same for the union
and for `𝒜₁`, so the second hypothesis holds with identity changes of the twisting lines. This
follows `pullback_map_regZeroSetRelabelTwistedOrientationIso_hom_comp_regZeroSetSliceOrientationIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.SliceOrientation`), which does the
same for a relabelling.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (the disjoint union property).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry MonoidalClosed
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w) [CommRing k]

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with the union,
on the first summand.** For finite `I ⊆ J`, let `W` be the regular zeros of the slice of the union,
`W₁` those of the slice of `𝒜₁`, `j_W : W₁ → W` the inclusion `regZeroSetSliceInl`, `w`, `w₁` the
inclusions of `W`, `W₁` in the regular zero sets and `ψ`, `ψ₁` their footprint maps. Write `R_X`
for the comparison `regZeroSetInlTwistedOrientationIso` at `X`, from the pullback along
`j_X : Z₁_X → Z_X` of the twisted orientation sheaf of the union to that of `𝒜₁`. Two morphisms
from `w₁^*` of the twisted sheaf of `𝒜₁` at `J` to `ψ₁^* j_I^*` of the twisted sheaf of the union
at `I` agree:

* `w₁^*` of the inverse of `R_J`, then the identification `w₁^* j_J^* ≅ j_W^* w^*` of
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the inclusions
  (`ofHom_subtypeVal_comp_regZeroSetInl`), then `j_W^*` of `regZeroSetSliceOrientationIso` of the
  union, then the identification `j_W^* ψ^* ≅ ψ₁^* j_I^*` for the square of the footprint maps
  (`ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint`);
* `regZeroSetSliceOrientationIso` of `𝒜₁`, then `ψ₁^*` of the inverse of `R_I`. -/
theorem pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSetSlice h)))).map
        (𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k J).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInl 𝒜₂ h).symm).inv.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceInl 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint 𝒜₂ h)).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I)) =
    (𝒜₁.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceFootprint h))).map
        (𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I).inv := by
  have hΦ :=
    𝒜₁.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInlOrientationIso
      𝒜₂ k h
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, regZeroSetInlTwistedOrientationIso_def,
    regZeroSetInlTwistedOrientationIso_def, regZeroSetTwistedOrientationPullbackIso_def,
    regZeroSetTwistedOrientationPullbackIso_def, ← regZeroSetInlOrientationIso_def,
    ← regZeroSetInlOrientationIso_def]
  have key := Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport
      (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInl 𝒜₂ h).symm
      (𝒜₁.ofHom_regZeroSetSliceInl_comp_regZeroSetSliceFootprint 𝒜₂ h)
      (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k J).symm (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I).symm
      (𝟙 _) (𝟙 _) (𝟙 _) (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      ((𝒜₁.union 𝒜₂).regZeroSetSliceNormalOrientationIso k h).hom
      (𝒜₁.regZeroSetSliceNormalOrientationIso k h).hom
      (by simpa only [Iso.symm_inv, sheafCompose_id, NatTrans.id_app, Category.id_comp] using hΦ)
      (by simp only [sheafCompose_id, NatTrans.id_app, Category.id_comp,
        CategoryTheory.Functor.map_id])
  simp only [Iso.symm_hom, sheafCompose_id, NatTrans.id_app, Category.id_comp,
    Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc] at key ⊢
  exact key

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with the union,
on the second summand.** The statement of
`pullback_map_regZeroSetInlTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso` for `𝒜₂`
in place of `𝒜₁`: with `W₂` the regular zeros of the slice of `𝒜₂`, the inclusion
`regZeroSetSliceInr : W₂ → W` and the comparisons `regZeroSetInrTwistedOrientationIso` of the
twisted orientation sheaves, the inverse comparison at `J` followed by the pullback of
`regZeroSetSliceOrientationIso` of the union is `regZeroSetSliceOrientationIso` of `𝒜₂` followed by
the inverse comparison at `I`, around the squares `ofHom_subtypeVal_comp_regZeroSetInr` and
`ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint`. -/
theorem pullback_map_regZeroSetInrTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSetSlice h)))).map
        (𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k J).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInr 𝒜₂ h).symm).inv.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k J)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetSliceInr 𝒜₂ h))).map
        ((𝒜₁.union 𝒜₂).regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜₁.ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint 𝒜₂ h)).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I)) =
    (𝒜₂.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₂.regZeroSetSliceFootprint h))).map
        (𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I).inv := by
  have hΦ :=
    𝒜₁.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetInrOrientationIso
      𝒜₂ k h
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, regZeroSetInrTwistedOrientationIso_def,
    regZeroSetInrTwistedOrientationIso_def, regZeroSetTwistedOrientationPullbackIso_def,
    regZeroSetTwistedOrientationPullbackIso_def, ← regZeroSetInrOrientationIso_def,
    ← regZeroSetInrOrientationIso_def]
  have key := Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport
      (𝒜₁.ofHom_subtypeVal_comp_regZeroSetInr 𝒜₂ h).symm
      (𝒜₁.ofHom_regZeroSetSliceInr_comp_regZeroSetSliceFootprint 𝒜₂ h)
      (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k J).symm (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I).symm
      (𝟙 _) (𝟙 _) (𝟙 _) (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      ((𝒜₁.union 𝒜₂).regZeroSetSliceNormalOrientationIso k h).hom
      (𝒜₂.regZeroSetSliceNormalOrientationIso k h).hom
      (by simpa only [Iso.symm_inv, sheafCompose_id, NatTrans.id_app, Category.id_comp] using hΦ)
      (by simp only [sheafCompose_id, NatTrans.id_app, Category.id_comp,
        CategoryTheory.Functor.map_id])
  simp only [Iso.symm_hom, sheafCompose_id, NatTrans.id_app, Category.id_comp,
    Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc] at key ⊢
  exact key


end TauCeti.ImplicitAtlasWithBoundary

end
