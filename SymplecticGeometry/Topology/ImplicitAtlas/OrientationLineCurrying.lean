/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.FiniteProjective.DualTensor
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineSplitting
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule

/-!
# Splittings of orientation lines: currying of internal homs and twists by dual lines

Let `ρ α` be real representations on finite-dimensional normed spaces `E α`, `k` a commutative
ring and `I ⊆ J ⊆ K` finite sets of indices. Write `L_X = k ⊗ o(E_X)` as an object of
`ModuleCat k`, `Λ₁ = L_(K∖J)`, `Λ₂ = L_(J∖I)` and `Λ = L_(K∖I)`. For `I ⊆ J`, the Koszul-signed
splitting `e_IJ : L_J ≃ L_(J∖I) ⊗ L_I` (`Representation.orientationSplittingKoszul`) gives the
precomposition `ihom L_J ⟶ ihom (L_(J∖I) ⊗ L_I)` with its inverse
(`Representation.orientationSplittingKoszulIso`, out of the monoidal product), which, followed
by internal currying, turns the internal hom out of `L_J` into the internal hom out of `L_I` of
that out of `L_(J∖I)`. The line `Λ` splits as `Λ₁ ⊗ Λ₂` along `LinearEquiv.piFinsetSdiffSdiff`
and the cross identification `TauCeti.baseChangeOrientationModuleCrossEquiv`.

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
  the same for sheaves of `k`-modules on a site, with `sheafCompose_map` of
  `CategoryTheory.MonoidalClosed.pre` and `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.

Both follow from the coherence of precomposition and currying with the associator,
`CategoryTheory.MonoidalClosed.pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq` and its sheaf
form `CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq`.

For `I ⊆ B`, the file also trades a twist by the dual line `L_B^∨` for an internal hom out of
`L_(B∖I)` followed by a twist by `L_I^∨`:

* `Representation.orientationSplittingKoszulTensorDualNatIso`: the natural isomorphism
  `H ⊗ L_B^∨ ≅ Hom(L_(B∖I), H) ⊗ L_I^∨` of functors of the `k`-module `H`, the case of
  `ModuleCat.tensorDualNatIsoOfTensorIso` for the inverse of the Koszul-signed splitting;
  `orientationSplittingKoszulTensorDualNatIso_hom_app_tmul` describes it on elements.
* `Representation.whiskerLeft_map_comp_orientationSplittingKoszulTensorDualNatIso_hom_app`: it is
  equivariant for `Γ_B`, acting on `L_B^∨` and on `L_I^∨` by the dual actions and on
  `Hom(L_(B∖I), H)` by precomposition with the inverse of the action on `L_(B∖I)`. Each action
  is multiplication by the sign of a determinant, and these signs multiply along
  `B = (B∖I) ⊔ I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1 (the
  orientation line of a real vector space) and 4.1.3 (the virtual orientation sheaf, whose
  compatibility with the footprint maps relates the twists by the orientation lines of `E_I`, `E_J`
  and `E_K`).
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
  [CommRing k] {I J K B : Finset A}

/-- **The splittings of orientation lines along `I ⊆ J ⊆ K`, as morphisms of `ModuleCat k`.**
With `L_X = k ⊗ o(E_X)`, `Λ₁ = L_(K∖J)` and `Λ₂ = L_(J∖I)`, let `κ : Λ₁ ⊗ Λ₂ ⟶ L_(K∖I)` be the
cross identification `Λ₁ ⊗ Λ₂ ≃ k ⊗ o(E_(K∖J) × E_(J∖I))` followed by the inverse of the
identification of orientation lines along `LinearEquiv.piFinsetSdiffSdiff`. Then `κ ▷ L_I`
followed by the inverse of the Koszul-signed splitting along `I ⊆ K` is the associator, followed
by `Λ₁ ◁` the inverse of the splitting along `I ⊆ J` and by the inverse of the splitting along
`J ⊆ K`. -/
theorem orientationSplittingKoszul_symm_whiskerRight_comp (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    ((baseChangeOrientationModuleCrossIso k
          (∀ α : (K \ J : Finset A), E α) (∀ α : (J \ I : Finset A), E α)).hom ≫
        ModuleCat.ofHom ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
          ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) ▷
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ≫
      (orientationSplittingKoszulIso ρ k (hIJ.trans hJK)).hom =
      (α_ _ _ _).hom ≫
        ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (K \ J : Finset A), E α)) ◁
          (orientationSplittingKoszulIso ρ k hIJ).hom ≫
        (orientationSplittingKoszulIso ρ k hJK).hom := by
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
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, baseChangeOrientationModuleCrossIso_hom_hom,
    orientationSplittingKoszulIso_hom_hom, LinearMap.comp_apply,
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
    pre (orientationSplittingKoszulIso ρ k (hIJ.trans hJK)).hom ≫
        (ihomCurryNatIso (L (K \ I)) (L I)).hom ≫
        Functor.whiskerRight
          ((pre (ModuleCat.ofHom ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
              ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) ≫
            pre (baseChangeOrientationModuleCrossIso k
              (∀ α : (K \ J : Finset A), E α) (∀ α : (J \ I : Finset A), E α)).hom) ≫
            (ihomCurryNatIso (L (K \ J)) (L (J \ I))).hom) (ihom (L I)) ≫
        (Functor.associator (ihom (L (K \ J))) (ihom (L (J \ I))) (ihom (L I))).hom =
      pre (orientationSplittingKoszulIso ρ k hJK).hom ≫
        (ihomCurryNatIso (L (K \ J)) (L J)).hom ≫
        Functor.whiskerLeft (ihom (L (K \ J)))
          (pre (orientationSplittingKoszulIso ρ k hIJ).hom ≫
            (ihomCurryNatIso (L (J \ I)) (L I)).hom) := by
  intro L
  have h := pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq _ _ _ _
    (orientationSplittingKoszul_symm_whiskerRight_comp ρ k hIJ hJK)
  simpa only [pre_map, Category.assoc] using h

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
    (sheafCompose_map T (pre (orientationSplittingKoszulIso ρ k (hIJ.trans hJK)).hom)).app G ≫
        (Sheaf.sheafComposeIhomTensorIso (L (K \ I)) (L I)).hom.app G ≫
        (sheafCompose T (ihom (L I))).map
          ((sheafCompose_map T (pre (ModuleCat.ofHom ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
              ).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app G ≫
            (sheafCompose_map T (pre (baseChangeOrientationModuleCrossIso k
              (∀ α : (K \ J : Finset A), E α) (∀ α : (J \ I : Finset A), E α)).hom)).app G ≫
            (Sheaf.sheafComposeIhomTensorIso (L (K \ J)) (L (J \ I))).hom.app G) =
      (sheafCompose_map T (pre (orientationSplittingKoszulIso ρ k hJK).hom)).app G ≫
        (Sheaf.sheafComposeIhomTensorIso (L (K \ J)) (L J)).hom.app G ≫
        (sheafCompose_map T (pre (orientationSplittingKoszulIso ρ k hIJ).hom) ≫
          (Sheaf.sheafComposeIhomTensorIso (L (J \ I)) (L I)).hom).app
          ((sheafCompose T (ihom (L (K \ J)))).obj G) := by
  intro L
  have h := Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_eq _ _ _ _
    (orientationSplittingKoszul_symm_whiskerRight_comp ρ k hIJ hJK) G
  simpa only [pre_map, sheafCompose_comp, NatTrans.comp_app, Category.assoc] using h

/-- **Twisting by the dual orientation line of `E_B` as an internal hom followed by a twist.**
For `I ⊆ B`, with `L_X = k ⊗ o(E_X)` and `L_X^∨` its `k`-linear dual, the natural isomorphism
`H ⊗ L_B^∨ ≅ Hom(L_(B∖I), H) ⊗ L_I^∨` of functors of a `k`-module `H`: the isomorphism
`ModuleCat.tensorDualNatIsoOfTensorIso` of the inverse `L_(B∖I) ⊗ L_I ≅ L_B` of the Koszul-signed
splitting (`orientationSplittingKoszulIso`), with no further sign. It applies since the
orientation lines are invertible, hence finite and projective. -/
def orientationSplittingKoszulTensorDualNatIso (h : I ⊆ B) :
    tensorRight (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule (∀ α : B, E α)))) ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (B \ I : Finset A), E α))) ⋙
        tensorRight (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule (∀ α : I, E α)))) :=
  ModuleCat.tensorDualNatIsoOfTensorIso (orientationSplittingKoszulIso ρ k h)

theorem orientationSplittingKoszulTensorDualNatIso_def (h : I ⊆ B) :
    orientationSplittingKoszulTensorDualNatIso ρ k h =
      ModuleCat.tensorDualNatIsoOfTensorIso (orientationSplittingKoszulIso ρ k h) :=
  (rfl)

/-- **`orientationSplittingKoszulTensorDualNatIso` on elements.** Let `s : L_(B∖I) ⊗ L_I ≅ L_B`
be `orientationSplittingKoszulIso`, the inverse of the Koszul-signed splitting. For `x ∈ L_(B∖I)`
and `y ∈ L_I`, read `Hom(L_(B∖I), H) ⊗ L_I^∨` through the evaluation `f ⊗ χ ↦ χ y • f x` (with
`f x` the internal-hom evaluation `ihom.ev`). Then the image of `v ⊗ φ`, for `v ∈ H` and
`φ ∈ L_B^∨`, is `φ (s (x ⊗ y)) • v`. -/
theorem orientationSplittingKoszulTensorDualNatIso_hom_app_tmul (h : I ⊆ B) (H : ModuleCat.{w} k)
    (v : H) (φ : Module.Dual k (k ⊗[ℤ] orientationModule (∀ α : B, E α)))
    (x : k ⊗[ℤ] orientationModule (∀ α : (B \ I : Finset A), E α))
    (y : k ⊗[ℤ] orientationModule (∀ α : I, E α)) :
    TensorProduct.lift ((LinearMap.lsmul k H).compl₁₂ (Module.Dual.eval k _ y)
        (((ihom.ev _).app H).hom ∘ₗ TensorProduct.mk k _ _ x)).flip
      ((orientationSplittingKoszulTensorDualNatIso ρ k h).hom.app H (v ⊗ₜ φ)) =
      φ ((orientationSplittingKoszulIso ρ k h).hom (x ⊗ₜ y)) • v := by
  rw [orientationSplittingKoszulTensorDualNatIso_def]
  exact ModuleCat.tensorDualNatIsoOfTensorIso_hom_app_tmul (orientationSplittingKoszulIso ρ k h) H v
    φ x y

/-- **`orientationSplittingKoszulTensorDualNatIso` is equivariant for `Γ_B`.** Let `I ⊆ B`,
`g ∈ Γ_B`, and let `λ` be the base change to `L_(B∖I) = k ⊗ o(E_(B∖I))` of the automorphism of
`o(E_(B∖I))` induced by the action of the restriction of `g` to `Γ_(B∖I)`. For every `k`-module
`H`, the action of `g` on `L_B^∨` (`dualOrientationLine`), followed by the isomorphism
`H ⊗ L_B^∨ ≅ Hom(L_(B∖I), H) ⊗ L_I^∨`, is the isomorphism followed by precomposition with `λ⁻¹`
tensored with the action of the restriction of `g` to `Γ_I` on `L_I^∨`. Each of these actions is
multiplication by the sign of a determinant, and the determinants multiply along
`B = (B ∖ I) ⊔ I` (`Representation.det_externalPi_sdiff_mul`). -/
theorem whiskerLeft_map_comp_orientationSplittingKoszulTensorDualNatIso_hom_app
    (h : I ⊆ B) (g : (α : B) → Γ α) (H : ModuleCat.{w} k) :
    H ◁ (dualOrientationLine k (externalPi fun α : B ↦ ρ α)).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
      (orientationSplittingKoszulTensorDualNatIso ρ k h).hom.app H =
    (orientationSplittingKoszulTensorDualNatIso ρ k h).hom.app H ≫
      ((pre (ModuleCat.ofHom
          (((externalPi fun α : (B \ I : Finset A) ↦ ρ α).toContinuousLinearEquiv
            (Finset.restrict₂ Finset.sdiff_subset g)).toLinearEquiv.orientationModuleEquiv
              |>.baseChange ℤ k _ _).symm.toLinearMap)).app H ⊗ₘ
        (dualOrientationLine k (externalPi fun α : I ↦ ρ α)).map
          (X := SingleObj.star _) (Y := SingleObj.star _) (Finset.restrict₂ h g)) := by
  set L := (externalPi fun α : (B \ I : Finset A) ↦ ρ α).toContinuousLinearEquiv
    (Finset.restrict₂ Finset.sdiff_subset g)
  have hL : (L.toLinearEquiv : _ →ₗ[ℝ] _) =
      externalPi (fun α : (B \ I : Finset A) ↦ ρ α) (Finset.restrict₂ Finset.sdiff_subset g) :=
    LinearMap.ext fun x ↦ toContinuousLinearEquiv_apply _ _ x
  set sF := SignType.sign (LinearMap.det (externalPi (fun α : (B \ I : Finset A) ↦ ρ α)
    (Finset.restrict₂ Finset.sdiff_subset g)))
  have hsF : (sF : ℤ) * sF = 1 := by
    have := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    rw [hL] at this
    rcases this.lt_or_gt with h' | h' <;> simp [sF, sign_neg, sign_pos, h']
  -- `λ⁻¹` is multiplication by the sign `sF`, as `λ` is and `sF² = 1`.
  have hF : ModuleCat.ofHom
      (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap =
      (sF : ℤ) • 𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (B \ I : Finset A), E α))) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    rw [ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
      LinearEquiv.baseChange_orientationModuleEquiv_apply_eq_sign_det_smul, hL, ModuleCat.hom_zsmul,
      ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hsF, one_smul]
  have hdet := congrArg SignType.sign (det_externalPi_sdiff_mul ρ h g)
  rw [sign_mul] at hdet
  have hl : ∀ {X Y : ModuleCat.{w} k} (a : ℤ),
      X ◁ (a • 𝟙 Y) = a • 𝟙 (MonoidalCategoryStruct.tensorObj X Y) :=
      fun {X Y} a ↦
    ((tensorLeft X).map_zsmul (f := 𝟙 Y) (r := a)).trans
      (congrArg (a • ·) ((tensorLeft X).map_id Y))
  have hr : ∀ {X Y : ModuleCat.{w} k} (a : ℤ),
      (a • 𝟙 X) ▷ Y = a • 𝟙 (MonoidalCategoryStruct.tensorObj X Y) :=
      fun {X Y} a ↦
    ((tensorRight Y).map_zsmul (f := 𝟙 X) (r := a)).trans
      (congrArg (a • ·) ((tensorRight Y).map_id X))
  have ht : ∀ {X Y : ModuleCat.{w} k} (a b : ℤ),
      (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (MonoidalCategoryStruct.tensorObj X Y) :=
    fun a b ↦ by
      rw [tensorHom_def, hl, hr, Preadditive.zsmul_comp, Category.id_comp, smul_smul]
  rw [dualOrientationLine_map_eq_sign_det_smul, dualOrientationLine_map_eq_sign_det_smul, hF,
    ModuleCat.pre_zsmul_app, pre_id, NatTrans.id_app]
  -- The objects of the components of the natural isomorphism are values of functors, which are
  -- monoidal products only by unfolding.
  erw [ht]
  rw [hl, ← hdet, SignType.coe_mul]
  erw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]
  -- The two sides differ only in the name `sF` for the sign of the determinant on `E_(B∖I)`.
  rfl

end Representation
