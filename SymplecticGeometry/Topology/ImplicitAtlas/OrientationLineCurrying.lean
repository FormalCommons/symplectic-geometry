/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.CategoryTheory.Sites.Whiskering
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineSplitting

/-!
# Splittings of orientation lines along `I ⊆ J ⊆ K` and the currying of internal homs

Let `ρ α` be real representations on finite-dimensional normed spaces `E α`, `k` a commutative
ring and `I ⊆ J ⊆ K` finite sets of indices. Write `L_X = k ⊗ o(E_X)` as an object of
`ModuleCat k`, `Λ₁ = L_(K∖J)`, `Λ₂ = L_(J∖I)` and `Λ = L_(K∖I)`. For `I ⊆ J`, the Koszul-signed
splitting `e_IJ : L_J ≃ L_(J∖I) ⊗ L_I` (`Representation.orientationSplittingKoszul`) gives the
precomposition `ihom L_J ⟶ ihom (L_(J∖I) ⊗ L_I)` with its inverse, which, followed by internal
currying, turns the internal hom out of `L_J` into the internal hom out of `L_I` of that out of
`L_(J∖I)`. The line `Λ` splits as `Λ₁ ⊗ Λ₂` along `LinearEquiv.piFinsetSdiffSdiff` and the cross
identification `TauCeti.baseChangeOrientationModuleCrossEquiv`.

This file shows that the two ways of turning the internal hom out of `L_K` into the threefold
internal hom out of `Λ₁`, `Λ₂` and `L_I` agree: through `I ⊆ K` and the splitting of `Λ`, or
through `J ⊆ K` and then `I ⊆ J`.

* `Representation.orientationSplittingKoszul_symm_whiskerRight_comp`: the identity
  `(κ ▷ L_I) ≫ e_IK⁻¹ = α ≫ (Λ₁ ◁ e_IJ⁻¹) ≫ e_JK⁻¹` of morphisms of `ModuleCat k`, for
  `κ : Λ₁ ⊗ Λ₂ ⟶ Λ` the inverse of the splitting of `Λ`. It combines
  `Representation.orientationSplittingKoszul_assoc` and
  `Representation.orientationSplittingKoszul_sdiff_trans_rTensor`.
* `Representation.orientationSplittingKoszul_internalHom_comp_ihomCurryNatIso_hom_eq`: the
  agreement of the two ways as natural transformations
  `ihom L_K ⟶ ihom Λ₁ ⋙ ihom Λ₂ ⋙ ihom L_I`, up to the associator of functors.
* `Representation.orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq`:
  the same for sheaves of `k`-modules on a site, with `sheafComposeMapIso` and
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.

Both follow from the coherence of precomposition and currying with the associator,
`CategoryTheory.MonoidalClosed.pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq` and its sheaf
form `CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  and Section A.6 (orientation lines and their splittings).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti
open scoped TensorProduct

universe u v w

namespace Representation

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type w}
  [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type w)
  [CommRing k] {I J K : Finset A}

/-- **The splittings of orientation lines along `I ⊆ J ⊆ K`, as morphisms of `ModuleCat k`.**
With `L_X = k ⊗ o(E_X)`, `Λ₁ = L_(K∖J)` and `Λ₂ = L_(J∖I)`, let `κ : Λ₁ ⊗ Λ₂ ⟶ L_(K∖I)` be the
cross identification `Λ₁ ⊗ Λ₂ ≃ k ⊗ o(E_(K∖J) × E_(J∖I))` followed by the inverse of the
identification of orientation lines along `LinearEquiv.piFinsetSdiffSdiff`. Then `κ ▷ L_I`
followed by the inverse of the Koszul-signed splitting along `I ⊆ K` is the associator, followed
by `Λ₁ ◁` the inverse of the splitting along `I ⊆ J` and by the inverse of the splitting along
`J ⊆ K`. -/
theorem orientationSplittingKoszul_symm_whiskerRight_comp (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (ModuleCat.ofHom (((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
          ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap ∘ₗ
          (baseChangeOrientationModuleCrossEquiv k
            (∀ α : (K \ J : Finset A), E α) (∀ α : (J \ I : Finset A), E α)).toLinearMap) :
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ J : Finset A), E α)) ⊗
          ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α)) ⟶
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ I : Finset A), E α))) ▷
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ≫
      (ModuleCat.ofHom
          (orientationSplittingKoszul ρ k (hIJ.trans hJK)).toLinearEquiv.symm.toLinearMap :
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ I : Finset A), E α)) ⊗
          ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ⟶
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : K, E α))) =
      (α_ _ _ _).hom ≫
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ J : Finset A), E α)) ◁
          (ModuleCat.ofHom (orientationSplittingKoszul ρ k hIJ).toLinearEquiv.symm.toLinearMap :
            ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α)) ⊗
              ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ⟶
            ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : J, E α))) ≫
        (ModuleCat.ofHom (orientationSplittingKoszul ρ k hJK).toLinearEquiv.symm.toLinearMap :
          ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ J : Finset A), E α)) ⊗
            ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : J, E α)) ⟶
          ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : K, E α))) := by
  -- `orientationSplittingKoszul_assoc`, with its splitting of `L_(K∖I)` rewritten by
  -- `orientationSplittingKoszul_sdiff_trans_rTensor`, inverted and applied to `α z`
  have key := orientationSplittingKoszul_assoc ρ k hIJ hJK
  rw [orientationSplittingKoszul_sdiff_trans_rTensor ρ k hIJ hJK] at key
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  have h := congrArg (fun e ↦ e.symm (_root_.TensorProduct.assoc k _ _ _ z)) key
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_rTensor, LinearEquiv.symm_lTensor] at h
  rw [LinearEquiv.trans_symm, LinearEquiv.symm_symm] at h
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ← LinearEquiv.coe_trans, ← LinearEquiv.coe_rTensor, ← LinearEquiv.coe_lTensor,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] using h

/-- **The splittings of orientation lines along `I ⊆ J ⊆ K` are compatible with the currying of
internal homs.** With `L_X = k ⊗ o(E_X)`, `Λ₁ = L_(K∖J)`, `Λ₂ = L_(J∖I)` and `Λ = L_(K∖I)`, the
following two natural transformations `ihom L_K ⟶ ihom Λ₁ ⋙ ihom Λ₂ ⋙ ihom L_I` agree:

* precomposition with the inverse of the Koszul-signed splitting `L_K ≃ Λ ⊗ L_I` along `I ⊆ K`,
  the currying `ihomCurryNatIso Λ L_I`, and, under `ihom L_I`, the precomposition with the
  inverse of the identification of orientation lines along `LinearEquiv.piFinsetSdiffSdiff`, the
  twist by the cross identification `Λ₁ ⊗ Λ₂ ≃ k ⊗ o(E_(K∖J) × E_(J∖I))`, and the currying
  `ihomCurryNatIso Λ₁ Λ₂`, followed by the associator of functors;
* precomposition with the inverse of the splitting `L_K ≃ Λ₁ ⊗ L_J` along `J ⊆ K`, the currying
  `ihomCurryNatIso Λ₁ L_J`, and, after `ihom Λ₁`, the precomposition with the inverse of the
  splitting `L_J ≃ Λ₂ ⊗ L_I` along `I ⊆ J` and the currying `ihomCurryNatIso Λ₂ L_I`. -/
theorem orientationSplittingKoszul_internalHom_comp_ihomCurryNatIso_hom_eq (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    let L : Finset A → ModuleCat.{w} k := fun X ↦
      ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : X, E α))
    (internalHom.mapIso (orientationSplittingKoszul ρ k
          (hIJ.trans hJK)).toLinearEquiv.symm.toModuleIso.op).hom ≫
        (ihomCurryNatIso (L (K \ I)) (L I)).hom ≫
        Functor.whiskerRight
          ((pre (ModuleCat.ofHom ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
              ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) ≫
            (internalHom.mapIso (baseChangeOrientationModuleCrossEquiv k
              (∀ α : (K \ J : Finset A), E α)
              (∀ α : (J \ I : Finset A), E α)).toModuleIso.op).hom :
              ihom (L (K \ I)) ⟶ ihom (L (K \ J) ⊗ L (J \ I))) ≫
            (ihomCurryNatIso (L (K \ J)) (L (J \ I))).hom) (ihom (L I)) ≫
        (Functor.associator (ihom (L (K \ J))) (ihom (L (J \ I))) (ihom (L I))).hom =
      (internalHom.mapIso
          (orientationSplittingKoszul ρ k hJK).toLinearEquiv.symm.toModuleIso.op).hom ≫
        (ihomCurryNatIso (L (K \ J)) (L J)).hom ≫
        Functor.whiskerLeft (ihom (L (K \ J)))
          ((internalHom.mapIso (orientationSplittingKoszul ρ k
              hIJ).toLinearEquiv.symm.toModuleIso.op).hom ≫
            (ihomCurryNatIso (L (J \ I)) (L I)).hom) := by
  intro L
  have h := pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq _ _ _ _
    (orientationSplittingKoszul_symm_whiskerRight_comp ρ k hIJ hJK)
  simp only [ModuleCat.ofHom_comp, pre_map, Category.assoc] at h
  simp only [Functor.mapIso_hom, Iso.op_hom, internalHom_map,
    Quiver.Hom.unop_op, LinearEquiv.toModuleIso_hom, Category.assoc]
  exact h

/-- **The splittings of orientation lines along `I ⊆ J ⊆ K` are compatible with the currying of
sheaves of internal homs.** This is
`orientationSplittingKoszul_internalHom_comp_ihomCurryNatIso_hom_eq` for a sheaf `G` of
`k`-modules on a site: with `L_X = k ⊗ o(E_X)`, `Λ₁ = L_(K∖J)`, `Λ₂ = L_(J∖I)` and
`Λ = L_(K∖I)`, the twist of `Hom(L_K, G)` along the inverse of the splitting along `I ⊆ K`, the
currying `Sheaf.sheafComposeIhomTensorIso Λ L_I`, and, under `Hom(L_I, -)`, the precomposition
with the inverse of the identification of orientation lines along
`LinearEquiv.piFinsetSdiffSdiff`, the twist by the cross identification and the currying
`Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂`, agree with the twist along the inverse of the splitting
along `J ⊆ K`, the currying `Sheaf.sheafComposeIhomTensorIso Λ₁ L_J`, and, at `Hom(Λ₁, G)`, the
twist along the inverse of the splitting along `I ⊆ J` and the currying
`Sheaf.sheafComposeIhomTensorIso Λ₂ L_I`. -/
theorem orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq
    {C : Type u} [Category.{v} C] (T : GrothendieckTopology C)
    [∀ X : ModuleCat.{w} k, T.HasSheafCompose (ihom X)] (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (G : Sheaf T (ModuleCat.{w} k)) :
    let L : Finset A → ModuleCat.{w} k := fun X ↦
      ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : X, E α))
    (sheafComposeMapIso T (internalHom.mapIso (orientationSplittingKoszul ρ k
          (hIJ.trans hJK)).toLinearEquiv.symm.toModuleIso.op)).hom.app G ≫
        (Sheaf.sheafComposeIhomTensorIso (L (K \ I)) (L I)).hom.app G ≫
        (sheafCompose T (ihom (L I))).map
          ((sheafCompose_map T (pre (ModuleCat.ofHom ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
              ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app G ≫
            (sheafComposeMapIso T (internalHom.mapIso (baseChangeOrientationModuleCrossEquiv k
              (∀ α : (K \ J : Finset A), E α)
              (∀ α : (J \ I : Finset A), E α)).toModuleIso.op)).hom.app G ≫
            (Sheaf.sheafComposeIhomTensorIso (L (K \ J)) (L (J \ I))).hom.app G) =
      (sheafComposeMapIso T (internalHom.mapIso (orientationSplittingKoszul ρ k
          hJK).toLinearEquiv.symm.toModuleIso.op)).hom.app G ≫
        (Sheaf.sheafComposeIhomTensorIso (L (K \ J)) (L J)).hom.app G ≫
        ((sheafComposeMapIso T (internalHom.mapIso (orientationSplittingKoszul ρ k
            hIJ).toLinearEquiv.symm.toModuleIso.op)).hom ≫
          (Sheaf.sheafComposeIhomTensorIso (L (J \ I)) (L I)).hom).app
          ((sheafCompose T (ihom (L (K \ J)))).obj G) := by
  intro L
  have h := Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq _ _ _ _
    (orientationSplittingKoszul_symm_whiskerRight_comp ρ k hIJ hJK) G
  simp only [ModuleCat.ofHom_comp, pre_map, sheafCompose_comp, NatTrans.comp_app,
    Category.assoc] at h
  simp only [sheafComposeMapIso_hom, Functor.mapIso_hom, Iso.op_hom, internalHom_map,
    Quiver.Hom.unop_op, LinearEquiv.toModuleIso_hom]
  exact h

end Representation
