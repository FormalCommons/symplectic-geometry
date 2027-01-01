/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LinearEquiv
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorEq
import SymplecticGeometry.Logic.Equiv.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.HomeomorphCompose
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The slice isomorphism under a homeomorphism across models

Let `φ : T' ≃ₜ T` be a homeomorphism between spaces charted with corners on models `J₁` on `E₀₁`
and `J₂` on `E₀₂` with `dim E₀₁ = dim E₀₂`. Let `ν : T → F` be a normal coordinate of the slice
`C ⊆ T` (`SymplecticGeometry.IsNormalCoordinate`), for a model `I` of the slice, and let
`ν' : T' → F'` be one of `C' ⊆ T'`, for a model `I₁` of the slice with `dim E₁ = dim E`, such
that `φ` maps `C'` onto `C` and `ν' = L ∘ ν ∘ φ` for a continuous linear equivalence
`L : F ≃L[ℝ] F'`. Write `φ_C : C' ≃ₜ C` for the restriction of `φ`.

`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq` says that
the slice isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` is natural
for these data: `φ_C^*` of the slice isomorphism of `ν`, followed by the comparison
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` of orientation sheaves along `φ_C`,
is the slice isomorphism of `ν'` after the twist is moved past `φ_C^*`, the pullbacks along
`C' → C → T` and `C' → T' → T` are identified, the comparison along `φ` is applied inside the
twist, and the twisting line `k ⊗ o_F` is carried to `k ⊗ o_F'` by the base change of Tau Ceti's
`LinearEquiv.orientationModuleEquiv` for `L`. The case `T' = T`, `F' = F` with pushforwards in
place of pullbacks is `Slice/Transport.lean`.

`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq_of_eq_comp`
is the case of the identity of `F`, so `ν' = ν ∘ φ`, with the twist by the identity of
`k ⊗ o_F` removed. For `φ` the identity of a space with two charted structures and `φ_C` a
`Homeomorph.setCongr`, it compares two equal normal coordinates of equal slices.

The proof chains statements that each change one datum. The comparison along `φ_C` is that of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the charts of `C` and of
`T` pulled back along `φ` (`orientationSheafPullbackIsoOfFinrankEq_def`); for these charts,
`ν ∘ φ` is a normal coordinate of `C'`, and
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage`
(`Slice/LocalHomeomorph.lean`) is the statement for `φ`. The change from `ν ∘ φ` to `L ∘ ν ∘ φ`
is `IsNormalCoordinate.sliceOrientationSheafIso_continuousLinearEquiv_comp_hom`
(`Slice/LinearEquiv.lean`), and the change from the pulled-back charts to the given ones, which
have the same manifold interiors (`Homeomorph.modelWithCornersInterior_eq_symm_chartedSpace`), is
`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq`
(`Slice/InteriorEq.lean`), with
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom` for the
charts of `C'`.

The pushforward form,
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph,
is the same naturality with pushforwards, for the identity of `F`: `(φ_C)_*` of the slice
isomorphism of `ν'`, followed by the transport
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ_C`,
through the slice isomorphism of `ν`, the inverse of the base change isomorphism
`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the square of `φ`, `φ_C` and the
inclusions, and the transport along `φ`. This is the shape of
`pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfHomeomorph`
(`Slice/Transport.lean`) for two spaces and two models. It follows from the pullback form for
`φ⁻¹` and `φ_C⁻¹`, composed with the isomorphism `φ_C⁻¹^* ≅ (φ_C)_*` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`: that isomorphism turns the transport along `φ_C`
into the pullback isomorphism along `φ_C⁻¹` (through
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
), and likewise along `φ`; it commutes with the twist (`TopCat.Sheaf`'s
`pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj_comp_pushforwardSheafComposeIso_inv`);
and it writes the inverse base change isomorphism through the identifications of pullbacks
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom`).
For the orientation sheaf of `T'`, the form along `φ` and this last one combine into
`baseChangeIso_inv_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`
(`OrientationSheaf/Equivariant.lean`).

`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv`
adds local homeomorphisms `ψ' : C' → N'` and `ψ : C → N` and a homeomorphism `χ : N' ≃ₜ N` with
`ψ ∘ φ_C = χ ∘ ψ'`: the slice isomorphisms followed by the inverses of the isomorphisms
`ψ'^* 𝔬_N' ≅ 𝔬_C'` and `ψ^* 𝔬_N ≅ 𝔬_C` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` correspond in the same way,
with the comparison along `χ` on the side of the footprints. It combines the pullback form with
the square
`orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`
(`OrientationSheaf/Equivariant.lean`), in which the comparisons along `ψ` cancel. Its case of the
identity of `F`, with `ν' = ν ∘ φ` and no twist between the two slice isomorphisms, is
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_of_eq.

Finally,
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
adds local homeomorphisms `ψ' : C' → N'` and `ψ : C → N` and a homeomorphism `χ : N' ≃ₜ N` with
`ψ ∘ φ_C = χ ∘ ψ'`, for `ν' = ν ∘ φ`. It says that the slice isomorphisms followed by the
inverses of the isomorphisms `ψ'^* 𝔬_N' ≅ 𝔬_C'` and `ψ^* 𝔬_N ≅ 𝔬_C` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` correspond in the same way,
with the transport along `χ` and the base change isomorphism of the square of `ψ`, `ψ'`, `φ_C` and
`χ` on the side of the footprints. It combines the pushforward form, as
the proof of
`TauCeti.ImplicitAtlasWithBoundary.pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary`
does for the boundary atlas, with the square
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph`
(`OrientationSheaf/Equivariant.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the maps of the atlas,
  which needs the comparison of the orientation sheaf of a slice with that of the ambient space,
  here natural under homeomorphisms) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₀₁ : Type w} [NormedAddCommGroup E₀₁] [NormedSpace ℝ E₀₁] [FiniteDimensional ℝ E₀₁]
  {H₀₁ : Type*} [TopologicalSpace H₀₁] {J₁ : ModelWithCorners ℝ E₀₁ H₀₁}
  {E₀₂ : Type w} [NormedAddCommGroup E₀₂] [NormedSpace ℝ E₀₂] [FiniteDimensional ℝ E₀₂]
  {H₀₂ : Type*} [TopologicalSpace H₀₂] {J₂ : ModelWithCorners ℝ E₀₂ H₀₂}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H₀₂ T] [T2Space T]
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀₁ T'] [T2Space T']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {ν : T → F} {C : Set T} {ν' : T' → F'} {C' : Set T'}
  (k : Type w) [CommRing k]

namespace IsNormalCoordinate

/-- **The slice isomorphism of sheaves under a homeomorphism across models, linear in the normal
coordinate.** Let `φ : T' ≃ₜ T` be a homeomorphism, `T'` charted on a model `J₁` on `E₀₁` and `T`
on `J₂` on `E₀₂` with `dim E₀₁ = dim E₀₂`. Let `ν` be a normal coordinate of `C ⊆ T` for a slice
model `I` on `E`, and `ν'` one of `C' ⊆ T'` for a slice model `I₁` on `E₁` with `dim E₁ = dim E`.
Let `φ_C : C' ≃ₜ C` agree with `φ`, and let `L : F ≃L[ℝ] F'` satisfy `ν' = L ∘ ν ∘ φ`. Write `i`,
`i'` for the inclusions of `C`, `C'`, `Hom(Λ, -)` and `Hom(Λ', -)` for the twists by
`Λ = k ⊗ o_F` and `Λ' = k ⊗ o_F'`, and `M : Λ ≃ Λ'` for the base change of
`LinearEquiv.orientationModuleEquiv` for `L`. Two morphisms
`φ_C^* Hom(Λ, i^* (orientationSheaf k T J₂)) ⟶ orientationSheaf k C' I₁` agree:

* `φ_C^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `φ_C`;
* the twist moved past `φ_C^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `φ_C^* i^* ≅ i'^* φ^*` of the pullbacks along the two factorizations of
  `C' → T` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `i'^*` of the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `φ`; then the precomposition with `M⁻¹`,
  which carries `Hom(Λ, -)` to `Hom(Λ', -)`, and `sliceOrientationSheafIso` of `ν'`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq
    (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (hφC : ∀ x, (φC x : T) = φ x) (L : F ≃L[ℝ] F')
    (hν : ν' = L ∘ ν ∘ φ) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I hE φC).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φC.toContinuousMap)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T J₂)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom φC.toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal C') ≫ TopCat.ofHom φ.toContinuousMap)
            (by ext x; exact hφC x)).hom.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C'))
            (g := TopCat.ofHom φ.toContinuousMap) rfl).inv.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
            (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE₀ φ).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₁)) ≫
      (h'.sliceOrientationSheafIso k).hom := by
  subst hν
  let := h.chartedSpace
  let := h'.chartedSpace
  have hgf : (ContinuousMap.subtypeVal C).comp φC.toContinuousMap =
      φ.toContinuousMap.comp (ContinuousMap.subtypeVal C') :=
    ContinuousMap.ext fun x ↦ hφC x
  have hS : C' = φ ⁻¹' C := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [mem_preimage, ← hφC ⟨x, hx⟩]
      exact (φC ⟨x, hx⟩).property
    · obtain ⟨y, hy⟩ := φC.surjective ⟨φ x, hx⟩
      obtain rfl : (y : T') = x := φ.injective ((hφC y).symm.trans (congrArg Subtype.val hy))
      exact y.property
  -- the charts of `T` pulled back to `T'`, for which `ν ∘ φ` is a normal coordinate of `C'`
  let c₀ : ChartedSpace H₀₂ T' := φ.symm.chartedSpace
  have h₀ : IsNormalCoordinate J₂ I (ν ∘ φ) C' :=
    hS ▸ h.comp_of_finrank_eq φ.isLocalHomeomorph rfl
  have hL := h₀.continuousLinearEquiv_comp L
  have hT' : J₁.interior T' = J₂.interior T' :=
    φ.modelWithCornersInterior_eq_symm_chartedSpace J₁ J₂ hE₀
  have hC₀ : (letI := h₀.chartedSpace; I.interior C') =
      (letI := (φC.symm.chartedSpace : ChartedSpace H C'); I.interior C') := by
    let := h₀.chartedSpace
    exact φC.modelWithCornersInterior_eq_symm_chartedSpace I I rfl
  set M := L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k (orientationModule F)
    (orientationModule F')
  -- the slice isomorphism of `L ∘ ν ∘ φ` through that of `ν ∘ φ`
  have hLin : (letI := hL.chartedSpace; (hL.sliceOrientationSheafIso k).hom) =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom M.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₂)) ≫
      (letI := h₀.chartedSpace; (h₀.sliceOrientationSheafIso k).hom) ≫
      eqToHom (orientationSheaf_eq_of_interior_eq k I h₀.chartedSpace hL.chartedSpace
        (h₀.interior_eq.trans hL.interior_eq.symm)) := by
    rw [← reassoc_of% (h₀.sliceOrientationSheafIso_continuousLinearEquiv_comp_hom k L)]
    simp
  -- the key step: the slice isomorphism of `ν ∘ φ` for the pulled-back charts through that of
  -- `ν'` for the given ones
  have key : (letI := h₀.chartedSpace; (h₀.sliceOrientationSheafIso k).hom) ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I I (c₁ := h₀.chartedSpace)
        (c₂ := (φC.symm.chartedSpace : ChartedSpace H C')) rfl hC₀) ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I (c₁ := h'.chartedSpace)
        (c₂ := (φC.symm.chartedSpace : ChartedSpace H C')) hE
        (φC.modelWithCornersInterior_eq_symm_chartedSpace I₁ I hE)).symm =
    (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
          (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE₀ hT').symm)) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom M.symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₁)) ≫
      (h'.sliceOrientationSheafIso k).hom := by
    -- write the slice isomorphism of `ν'` through that of `L ∘ ν ∘ φ`, move the precomposition
    -- with `M⁻¹` before the twist of the equality of the orientation sheaves of `T'`, and cancel
    -- that equality with its inverse
    rw [← h'.sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq k hL hT' hE₀ hE,
      ← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
    simp only [eqToHom_trans, eqToHom_refl]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, hLin]
    -- the precompositions with `M⁻¹` and with `M` cancel
    simp only [Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← sheafCompose_comp, ← MonoidalClosed.pre_map,
      show ModuleCat.ofHom M.toLinearMap ≫ ModuleCat.ofHom M.symm.toLinearMap = 𝟙 _ by
        ext; simp, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp]
    simp
  -- unfold the comparison along `φ_C`, and change the charts of `C'` to those of `ν ∘ φ`
  rw [orientationSheafPullbackIsoOfFinrankEq_def k I₁ I, Iso.trans_hom, eqToIso.hom,
    ← orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom_assoc k I I I
      (c₁ := h₀.chartedSpace) (c₂ := (φC.symm.chartedSpace : ChartedSpace H C')) hC₀
      φC.toContinuousMap φC.isLocalHomeomorph, ← Category.assoc]
  -- the statement for the local homeomorphism `φ`. Its sheaves on `C'` are written over the site
  -- of `TopCat.of C'` with the carrier unfolded, unlike those of the goal, so `rw` does not find
  -- the pattern, and `erw` matches it up to that unfolding; the same holds for `key`
  erw [h.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage k φ.isLocalHomeomorph hS h₀
      φC.isLocalHomeomorph hgf, Category.assoc, Category.assoc, key]
  rw [orientationSheafPullbackIsoOfFinrankEq_def k J₁ J₂, Iso.trans_hom, eqToIso.hom]
  simp only [Functor.map_comp, Category.assoc]

/-- **The slice isomorphism of sheaves under a homeomorphism across models.** This is the case of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq` for the
identity of `F`. Let `φ : T' ≃ₜ T` be a homeomorphism, `T'` charted on a model `J₁` on `E₀₁` and
`T` on `J₂` on `E₀₂` with `dim E₀₁ = dim E₀₂`. Let `ν` be a normal coordinate of `C ⊆ T` for a
slice model `I` on `E`, and `ν'` one of `C' ⊆ T'` for a slice model `I₁` on `E₁` with
`dim E₁ = dim E`, both with values in `F`. Let `φ_C : C' ≃ₜ C` agree with `φ`, and let
`ν' = ν ∘ φ`. Write `i`, `i'` for the inclusions of `C`, `C'`, and `Hom(Λ, -)` for the twist by
`Λ = k ⊗ o_F`. Two morphisms
`φ_C^* Hom(Λ, i^* (orientationSheaf k T J₂)) ⟶ orientationSheaf k C' I₁` agree:

* `φ_C^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `φ_C`;
* the twist moved past `φ_C^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `φ_C^* i^* ≅ i'^* φ^*` of the pullbacks along the two factorizations of
  `C' → T` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `i'^*` of the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `φ`; then `sliceOrientationSheafIso` of `ν'`.

For `φ` the identity of a space with two charted structures, and `φ_C` the
`Homeomorph.setCongr` of an equality of slices, this compares two normal coordinates of the same
slice. -/
theorem pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq_of_eq_comp
    {ν' : T' → F} (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (hφC : ∀ x, (φC x : T) = φ x) (hν : ν' = ν ∘ φ) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I hE φC).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φC.toContinuousMap)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T J₂)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom φC.toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal C') ≫ TopCat.ofHom φ.toContinuousMap)
            (by ext x; exact hφC x)).hom.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C'))
            (g := TopCat.ofHom φ.toContinuousMap) rfl).inv.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
            (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE₀ φ).hom) ≫
      (h'.sliceOrientationSheafIso k).hom := by
  have key := h.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq
    k h' hE₀ hE φ φC hφC (ContinuousLinearEquiv.refl ℝ F)
    (by rw [ContinuousLinearEquiv.coe_refl', Function.id_comp, hν])
  -- the twist by the identity of `F` is the identity
  simp only [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl,
    LinearEquiv.baseChange_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
    Category.id_comp] at key
  exact key

/-- **The slice comparison with the footprint under homeomorphisms, linear in the normal
coordinate.** With the data of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq`
(`φ : T' ≃ₜ T`, its restriction `φ_C : C' ≃ₜ C`, normal coordinates `ν` of `C ⊆ T` and `ν'` of
`C' ⊆ T'`, and `L : F ≃L[ℝ] F'` with `ν' = L ∘ ν ∘ φ`), let `N'` and `N` be charted on models
`K₁` on `E₁` and `K` on `E`, let `ψ' : C' → N'` and `ψ : C → N` be local homeomorphisms, and let
`χ : N' ≃ₜ N` be a homeomorphism with `ψ ∘ φ_C = χ ∘ ψ'`. Write `σ'` and `σ` for the slice
isomorphisms of `ν'` and `ν` followed by the inverses of the isomorphisms `ψ'^* 𝔬_N' ≅ 𝔬_C'` and
`ψ^* 𝔬_N ≅ 𝔬_C` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, `i`, `i'` for the
inclusions of `C`, `C'`, and `M : Λ ≃ Λ'` for the base change of
`LinearEquiv.orientationModuleEquiv` for `L`, where `Λ = k ⊗ o_F` and `Λ' = k ⊗ o_F'`. Two morphisms
`φ_C^* Hom(Λ, i^* (orientationSheaf k T J₂)) ⟶ ψ'^* (orientationSheaf k N' K₁)` agree:

* `φ_C^*` of `σ`, then the identification `φ_C^* ψ^* ≅ ψ'^* χ^*`
  (`TopCat.Sheaf.pullbackCompIsoOfComm`), then `ψ'^*` of the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `χ`;
* the twist moved past `φ_C^*`, then the twist of the identification `φ_C^* i^* ≅ i'^* φ^*`
  followed by `i'^*` of the comparison along `φ`; then the precomposition with `M⁻¹`, and `σ'`.

This is the pullback form of
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv,
with a linear equivalence of the normal factors. -/
theorem
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
    {N : Type w} [TopologicalSpace N] [T2Space N] {N' : Type w} [TopologicalSpace N'] [T2Space N']
    {H₂ : Type*} [TopologicalSpace H₂] (K : ModelWithCorners ℝ E H₂) [ChartedSpace H₂ N]
    {H₂' : Type*} [TopologicalSpace H₂'] (K₁ : ModelWithCorners ℝ E₁ H₂') [ChartedSpace H₂' N']
    (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (χ : N' ≃ₜ N) (hφC : ∀ x, (φC x : T) = φ x) (L : F ≃L[ℝ] F')
    (hν : ν' = L ∘ ν ∘ φ) (ψ : C(C, N)) (ψ' : C(C', N')) (hψ : IsLocalHomeomorph ψ)
    (hψ' : IsLocalHomeomorph ψ') (hw : ∀ x, ψ (φC x) = χ (ψ' x)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)).map
        ((h.sliceOrientationSheafIso k).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I K ψ hψ).inv) ≫
      (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (f := TopCat.ofHom φC.toContinuousMap)
        (g := TopCat.ofHom ψ) (f' := TopCat.ofHom ψ') (g' := TopCat.ofHom χ.toContinuousMap)
        (by ext x; exact hw x)).hom.app (orientationSheaf k N K) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfFinrankEq k K₁ K hE χ).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φC.toContinuousMap)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T J₂)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom φC.toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal C') ≫ TopCat.ofHom φ.toContinuousMap)
            (by ext x; exact hφC x)).hom.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C'))
            (g := TopCat.ofHom φ.toContinuousMap) rfl).inv.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
            (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE₀ φ).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₁)) ≫
      (h'.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ K₁ ψ' hψ').inv := by
  let := h.chartedSpace
  let := h'.chartedSpace
  -- the comparisons along `ψ`, `ψ'`, `φ_C` and `χ`, written to give the composite along `ψ⁻¹`
  -- and `χ` through the one along `φ_C`
  have hfp :=
    orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k I₁ I K₁ K hE φC χ ψ ψ' hψ hψ' hw
  simp only [← Category.assoc] at hfp
  rw [← Iso.comp_inv_eq] at hfp
  simp only [Category.assoc] at hfp
  -- the comparisons along `ψ` cancel, and the slice isomorphisms are related along `φ_C`
  rw [Functor.map_comp, Category.assoc, ← hfp, Iso.inv_hom_id_map_assoc,
    reassoc_of% (h.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq
      k h' hE₀ hE φ φC hφC L hν)]

/-- **The slice comparison with the footprint under homeomorphisms, for the identity of the normal
factor.** The case of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv`
in which `ν'` also takes values in `F` and `ν' = ν ∘ φ`, with the twist by the identity of
`Λ = k ⊗ o_F` removed. With `σ'`, `σ`, `i`, `i'` as there, two morphisms
`φ_C^* Hom(Λ, i^* (orientationSheaf k T J₂)) ⟶ ψ'^* (orientationSheaf k N' K₁)` agree:

* `φ_C^*` of `σ`, then the identification `φ_C^* ψ^* ≅ ψ'^* χ^*`
  (`TopCat.Sheaf.pullbackCompIsoOfComm`), then `ψ'^*` of the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along `χ`;
* the twist moved past `φ_C^*`, then the twist of the identification `φ_C^* i^* ≅ i'^* φ^*`
  followed by `i'^*` of the comparison along `φ`; then `σ'`. -/
theorem
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_of_eq
    {N : Type w} [TopologicalSpace N] [T2Space N] {N' : Type w} [TopologicalSpace N'] [T2Space N']
    {H₂ : Type*} [TopologicalSpace H₂] (K : ModelWithCorners ℝ E H₂) [ChartedSpace H₂ N]
    {H₂' : Type*} [TopologicalSpace H₂'] (K₁ : ModelWithCorners ℝ E₁ H₂') [ChartedSpace H₂' N']
    {ν' : T' → F} (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (χ : N' ≃ₜ N) (hφC : ∀ x, (φC x : T) = φ x) (hν : ν' = ν ∘ φ)
    (ψ : C(C, N)) (ψ' : C(C', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : ∀ x, ψ (φC x) = χ (ψ' x)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φC.toContinuousMap)).map
        ((h.sliceOrientationSheafIso k).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I K ψ hψ).inv) ≫
      (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (f := TopCat.ofHom φC.toContinuousMap)
        (g := TopCat.ofHom ψ) (f' := TopCat.ofHom ψ') (g' := TopCat.ofHom χ.toContinuousMap)
        (by ext x; exact hw x)).hom.app (orientationSheaf k N K) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfFinrankEq k K₁ K hE χ).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φC.toContinuousMap)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T J₂)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom φC.toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal C') ≫ TopCat.ofHom φ.toContinuousMap)
            (by ext x; exact hφC x)).hom.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C'))
            (g := TopCat.ofHom φ.toContinuousMap) rfl).inv.app (orientationSheaf k T J₂) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C'))).map
            (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE₀ φ).hom) ≫
      (h'.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ K₁ ψ' hψ').inv := by
  have key :=
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
    k K K₁ h h' hE₀ hE φ φC χ hφC (ContinuousLinearEquiv.refl ℝ F)
    (by rw [ContinuousLinearEquiv.coe_refl', Function.id_comp, hν]) ψ ψ' hψ hψ' hw
  -- the twist by the identity of `F` is the identity
  simp only [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl,
    LinearEquiv.baseChange_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
    Category.id_comp] at key
  exact key

end IsNormalCoordinate

namespace IsNormalCoordinate

/-- **The slice isomorphism of sheaves under a homeomorphism across models, pushforward form.**
With the data of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq_of_eq_comp`
(`φ : T' ≃ₜ T`, its restriction `φ_C : C' ≃ₜ C`, normal coordinates `ν` of `C ⊆ T` and `ν'` of
`C' ⊆ T'` with values in `F` and `ν' = ν ∘ φ`), write `i`, `i'` for the inclusions of `C`,
`C'`, and `Hom(Λ, -)` for the twist by `Λ = k ⊗ o_F`. In `TopCat`, `φ`
and `φ_C` are written `(TopCat.isoOfHomeo φ).hom` and `(TopCat.isoOfHomeo φ_C).hom`, as in the
sources of the transports along them. Two morphisms
`(φ_C)_* Hom(Λ, i'^* (orientationSheaf k T' J₁)) ⟶ orientationSheaf k C I` agree:

* `(φ_C)_*` of `sliceOrientationSheafIso` of `ν'`, then the transport
  `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ_C`;
* the twist moved past `(φ_C)_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`), then
  the twist of the inverse `(φ_C)_* i'^* ⟶ i^* φ_*` of the base change isomorphism
  (`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`) of the square `i ∘ φ_C = φ ∘ i'`, then
  `i^*` of the transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ`; then
  `sliceOrientationSheafIso` of `ν`. -/
theorem
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    {ν' : T' → F} (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (hφC : ∀ x, (φC x : T) = φ x) (hν : ν' = ν ∘ φ) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC).hom).map
        (h'.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I hE φC).hom =
    (TopCat.Sheaf.pushforwardSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC).hom
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₁))).inv ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of T') (Y := TopCat.of T) φ)
          (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C'))
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) (by ext x; simp [hφC])).inv.app
          (orientationSheaf k T' J₁) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k J₁ J₂ hE₀ φ).hom) ≫
      (h.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  let := h'.chartedSpace
  have hφC' : ∀ x, (φC.symm x : T') = φ.symm x := by
    simpa using Equiv.symm_apply_comm_of_apply_comm φC.toEquiv φ.toEquiv hφC
  have hν' : ν = ν' ∘ φ.symm := by
    subst hν
    ext x
    simp
  have key :=
    h'.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq_of_eq_comp
      k h hE₀.symm hE.symm φ.symm φC.symm hφC' hν'
  -- compose both sides with the isomorphism `φ_C⁻¹^* ≅ (φ_C)_*`; on the left, its naturality and
  -- the comparison of the transports along `φ_C` and `φ_C⁻¹` give the pullback form for `φ⁻¹`
  refine (cancel_epi ((TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
    (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)).hom.app _)).1 ?_
  refine Eq.trans ((TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
    (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)).hom.naturality_assoc
    (h'.sliceOrientationSheafIso k).hom
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I hE φC).hom).symm ?_
  -- the lemma's name is too long to be indented
  have hC :=
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
      k I₁ I hE φC
  -- move the transport `eqToHom` of `hC` along `TopCat.isoOfHomeo_inv` to the front, apply
  -- `key`, and carry it past the twist and into the identification of the pullbacks
  have e := TopCat.isoOfHomeo_inv (X := TopCat.of C') (Y := TopCat.of C) φC
  rw [hC, ← Category.assoc,
    eqToHom_naturality (fun g ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) g).map
      (h'.sliceOrientationSheafIso k).hom) e,
    Category.assoc, key, TopCat.Sheaf.eqToHom_comp_pullbackSheafComposeIso_hom_app_assoc _ _ e,
    ← Functor.map_comp_assoc, TopCat.Sheaf.eqToHom_comp_pullbackCompIsoOfEq_hom_app_assoc e]
  -- the twist moved past the pullback along `φ_C⁻¹` and past the pushforward along `φ_C`
  open TopCat.Sheaf in
  refine Eq.trans ?_ (
    pullbackInvIsoPushforwardHom_hom_app_sheafCompose_obj_comp_pushforwardSheafComposeIso_inv_assoc
      𝕆ᵥ[k] F
      (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)
      ((pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
        (orientationSheaf k T' J₁)) _).symm
  refine whisker_eq _ ?_
  -- the inverse of the base change isomorphism and the transport along `φ`, through
  -- `pullbackInvIsoPushforwardHom` and the pullback isomorphism along `φ⁻¹`
  have eB' := (Iso.eq_inv_comp ((TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
      (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)).app
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
        (orientationSheaf k T' J₁)))).1
    (baseChangeIso_inv_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
      k J₁ J₂ hE₀ φ φC hφC)
  exact (eq_whisker (congrArg (sheafCompose _ _).map eB'.symm) _).trans
    (Functor.map_comp_assoc _ _ _ _)

/-- **The slice comparison with the footprint under homeomorphisms.** With the data of
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
(so `ν' = ν ∘ φ`), let `N'` and `N` be charted on models `K₁` on `E₁` and
`K` on `E`, let `ψ' : C' → N'` and `ψ : C → N` be local homeomorphisms, and let `χ : N' ≃ₜ N`
be a homeomorphism with `ψ ∘ φ_C = χ ∘ ψ'`. Write `σ'` and `σ` for the slice isomorphisms of
`ν'` and `ν` followed by the inverses of the isomorphisms `ψ'^* 𝔬_N' ≅ 𝔬_C'` and
`ψ^* 𝔬_N ≅ 𝔬_C` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`. Two morphisms
`(φ_C)_* Hom(Λ, i'^* (orientationSheaf k T' J₁)) ⟶ ψ^* (orientationSheaf k N K)` agree:

* `(φ_C)_*` of `σ'`, then the inverse `(φ_C)_* ψ'^* ⟶ ψ^* χ_*` of the base change isomorphism
  (`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`) of the square `ψ ∘ φ_C = χ ∘ ψ'`, then
  `ψ^*` of the transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `χ`;
* the twist moved past `(φ_C)_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`), then the twist of
  the inverse `(φ_C)_* i'^* ⟶ i^* φ_*` of the base change isomorphism of the square
  `i ∘ φ_C = φ ∘ i'`, then `i^*` of the transport along `φ`, then `σ`. -/
theorem
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv
    {N : Type w} [TopologicalSpace N] [T2Space N] {N' : Type w} [TopologicalSpace N'] [T2Space N']
    {H₂ : Type*} [TopologicalSpace H₂] (K : ModelWithCorners ℝ E H₂) [ChartedSpace H₂ N]
    {H₂' : Type*} [TopologicalSpace H₂'] (K₁ : ModelWithCorners ℝ E₁ H₂') [ChartedSpace H₂' N']
    {ν' : T' → F} (h : IsNormalCoordinate J₂ I ν C) (h' : IsNormalCoordinate J₁ I₁ ν' C')
    (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂) (hE : finrank ℝ E₁ = finrank ℝ E)
    (φ : T' ≃ₜ T) (φC : C' ≃ₜ C) (χ : N' ≃ₜ N) (hφC : ∀ x, (φC x : T) = φ x) (hν : ν' = ν ∘ φ)
    (ψ : C(C, N)) (ψ' : C(C', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : ∀ x, ψ (φC x) = χ (ψ' x)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC).hom).map
        ((h'.sliceOrientationSheafIso k).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ K₁ ψ' hψ').inv) ≫
      (TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ)
        (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)
        (f' := TopCat.ofHom ψ') (f := TopCat.ofHom ψ) (by ext x; exact (hw x).symm)).inv.app
        (orientationSheaf k N' K₁) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k K₁ K hE χ).hom =
    (TopCat.Sheaf.pushforwardSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC).hom
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
          (orientationSheaf k T' J₁))).inv ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of T') (Y := TopCat.of T) φ)
          (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C'))
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) (by ext x; simp [hφC])).inv.app
          (orientationSheaf k T' J₁) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k J₁ J₂ hE₀ φ).hom) ≫
      (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I K ψ hψ).inv := by
  let := h.chartedSpace
  let := h'.chartedSpace
  -- the naturality of the slice isomorphisms
  have hslice :=
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    k h h' hE₀ hE φ φC hφC hν
  -- the square of the transports along `φ_C`, `χ` and the footprint maps; as `φ_C` is a
  -- homeomorphism, its base change morphism is the base change isomorphism
  have hfoot :=
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph
      k I₁ I K₁ K hE φC χ ψ ψ' hψ hψ' hw
  rw [← TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom (ModuleCat.{w} k)
    (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ)
    (TopCat.isoOfHomeo (X := TopCat.of C') (Y := TopCat.of C) φC), ← Iso.comp_inv_eq] at hfoot
  simp only [Functor.map_comp, Category.assoc, ← hfoot, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_map_assoc]
  rw [reassoc_of% hslice]
  simp only [Functor.map_comp, Category.assoc]

end IsNormalCoordinate

end SymplecticGeometry

end
