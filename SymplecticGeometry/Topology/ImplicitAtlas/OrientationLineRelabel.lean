/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineSplitting
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineTwist
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic
public import TauCeti.Algebra.Group.Pi.Finset
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
import SymplecticGeometry.RepresentationTheory.Pi.External
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Relabelling the orientation line of `E_I` along an embedding of indices

Let `ρ α` be real representations of groups `Γ α` on finite-dimensional normed spaces `E α`,
indexed by `α : A`, and `f : A' ↪ A` an embedding. The relabelling of an implicit atlas along `f`
has, at a finite `I ⊆ A'`, the obstruction space `∏_(α ∈ I) E_(f α)` with the action of
`∏_(α ∈ I) Γ_(f α)`, while the atlas has at `f I` the space `E_(f I) = ∏_(α ∈ f I) E_α` with the
action of `Γ_(f I)`. This file compares their orientation lines.

* `Representation.orientationPiFinsetMap`: the identification
  `k ⊗ o(∏_(α ∈ I) E_(f α)) ≃ k ⊗ o(E_(f I))`, the scalar extension of
  `LinearEquiv.orientationModuleEquiv` along the relabelling of coordinates
  `LinearEquiv.piFinsetMap`. It is an equivalence of representations of
  `∏_(α ∈ I) Γ_(f α)`, acting on the target through the relabelling isomorphism
  `MulEquiv.piFinsetMap Γ f I` onto `Γ_(f I)`: both actions are by the sign of a determinant, and
  the two determinants agree (`Representation.det_externalPi_piFinsetMap`).
* `Representation.orientationSplitting_trans_congr_orientationPiFinsetMap` and
  `Representation.orientationSplittingKoszul_trans_congr_orientationPiFinsetMap`: for `I ⊆ J`,
  the identifications at `I`, at `J ∖ I` and at `J` commute with the splittings
  `Representation.orientationSplitting` and `Representation.orientationSplittingKoszul` of the
  two orientation lines, once `(J ∖ I).map f` is identified with `J.map f ∖ I.map f`
  (`Finset.map_sdiff`) along `LinearEquiv.piFinsetCongr`. The Koszul signs agree since the
  relabelled products have the same dimensions.
* `whiskerRight_comp_orientationSplittingKoszulIso_hom_comp_orientationPiFinsetMap_symm` and
  `sheafCompose_map_pre_orientationPiFinsetMap_comp_sheafComposeIhomTensorIso_hom_eq`, in the
  namespace `Representation`: the same compatibility with the inverses
  `Representation.orientationSplittingKoszulIso` of the splittings, as an identity of morphisms
  of `ModuleCat k`, and for the twists of a sheaf of `k`-modules by them followed by the currying
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`. The sheaf form follows from the identity by
  the general lemma `sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_comp_eq`
  in the namespace `CategoryTheory.Sheaf`, as
  `orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq`
  (`OrientationLineCurrying.lean`) follows from its identity on lines.

The equivariance follows the step on determinants of Tau Ceti's
`TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1 (the
  orientation line of a real vector space) and 4.1.3 (the virtual orientation sheaf, twisted by the
  orientation lines of the obstruction spaces `E_I`).
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct TauCeti.ImplicitAtlasWithBoundary

universe u v w

namespace Representation

variable {A A' : Type w} {Γ : A → Type*} [∀ α, Group (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type w)
  [CommRing k] (f : A' ↪ A)

/-- **The relabelling of the orientation line of `E_I` along an embedding `f : A' ↪ A`**,
`k ⊗ o(∏_(α ∈ I) E_(f α)) ≃ k ⊗ o(E_(f I))`: the scalar extension of the identification of
orientation lines along the relabelling of coordinates `LinearEquiv.piFinsetMap`. It intertwines
the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on the source with the action of its relabelling
`MulEquiv.piFinsetMap Γ f I g ∈ Γ_(f I)` on the target. -/
def orientationPiFinsetMap (I : Finset A') :
    ((externalPi fun α : I ↦ ρ (f α)).orientation.baseChange k).Equiv
      (((externalPi fun α : I.map f ↦ ρ α).orientation.baseChange k).comp
        (MulEquiv.piFinsetMap Γ f I).toMonoidHom) :=
  .mk ((LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _) fun g ↦ by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      baseChange_orientation_eq_sign_det_smul, det_externalPi_piFinsetMap ρ f I g,
      LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]

/-- The relabelling of orientation lines, as a linear equivalence, is the scalar extension of the
identification of orientation lines along `LinearEquiv.piFinsetMap`. -/
theorem orientationPiFinsetMap_toLinearEquiv (I : Finset A') :
    (orientationPiFinsetMap ρ k f I).toLinearEquiv =
      (LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _ :=
  (rfl)

/-- The relabelling of orientation lines is the scalar extension of the identification of
orientation lines along `LinearEquiv.piFinsetMap`. -/
theorem orientationPiFinsetMap_apply (I : Finset A')
    (y : k ⊗[ℤ] orientationModule (∀ α : I, E (f α))) :
    orientationPiFinsetMap ρ k f I y =
      (LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _ y :=
  (rfl)

variable [DecidableEq A] [DecidableEq A'] {f} {I J : Finset A'}

/-- **The relabelling of orientation lines commutes with their splittings**, for `I ⊆ J`.
Splitting `k ⊗ o(∏_(α ∈ J) E_(f α))` along `I ⊆ J` and relabelling the two factors, with
`(J ∖ I).map f` read as `J.map f ∖ I.map f` along `LinearEquiv.piFinsetCongr`, agrees with
relabelling and then splitting `k ⊗ o(E_(f J))` along `f I ⊆ f J`. -/
theorem orientationSplitting_trans_congr_orientationPiFinsetMap (h : I ⊆ J) :
    (orientationSplitting (fun α ↦ ρ (f α)) k h).toLinearEquiv ≪≫ₗ
        TensorProduct.congr (orientationPiFinsetMap ρ k f I).toLinearEquiv
          ((orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
            (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
              ).orientationModuleEquiv.baseChange ℤ k _ _) =
      (orientationPiFinsetMap ρ k f J).toLinearEquiv ≪≫ₗ
        (orientationSplitting ρ k (Finset.map_subset_map.2 h)).toLinearEquiv := by
  have hX : (orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
      (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
        ).orientationModuleEquiv.baseChange ℤ k _ _ =
        (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
          ).orientationModuleEquiv.baseChange ℤ k _ _ := by
    rw [orientationPiFinsetMap_toLinearEquiv, LinearEquiv.orientationModuleEquiv_trans,
      LinearEquiv.baseChange_trans]
  ext y
  have hnat := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_congr k
    (LinearEquiv.piFinsetMap ℝ E f I)
    (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
      LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)))
  simp only [LinearEquiv.trans_apply] at hnat
  rw [hX, orientationPiFinsetMap_toLinearEquiv, LinearEquiv.trans_apply,
    orientationSplitting_toLinearEquiv, LinearEquiv.trans_apply,
    hnat, LinearEquiv.trans_apply, orientationSplitting_toLinearEquiv, LinearEquiv.trans_apply,
    orientationPiFinsetMap_toLinearEquiv]
  congr 1
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, ← LinearEquiv.baseChange_trans,
    ← LinearEquiv.baseChange_trans, ← LinearEquiv.orientationModuleEquiv_trans,
    ← LinearEquiv.orientationModuleEquiv_trans]
  congr 3
  exact (LinearEquiv.piFinsetMap_trans_piFinsetSdiff ℝ E f h).symm

/-- **The relabelling of orientation lines commutes with their Koszul-signed splittings**, for
`I ⊆ J`. Splitting `k ⊗ o(∏_(α ∈ J) E_(f α))` by `orientationSplittingKoszul` along `I ⊆ J` and
relabelling the two factors, with `(J ∖ I).map f` read as `J.map f ∖ I.map f` along
`LinearEquiv.piFinsetCongr`, agrees with relabelling and then splitting `k ⊗ o(E_(f J))` along
`f I ⊆ f J`. The two signs agree, since relabelling keeps the dimensions of the factors. -/
theorem orientationSplittingKoszul_trans_congr_orientationPiFinsetMap (h : I ⊆ J) :
    (orientationSplittingKoszul (fun α ↦ ρ (f α)) k h).toLinearEquiv ≪≫ₗ
        TensorProduct.congr
          ((orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
            (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
              ).orientationModuleEquiv.baseChange ℤ k _ _)
          (orientationPiFinsetMap ρ k f I).toLinearEquiv =
      (orientationPiFinsetMap ρ k f J).toLinearEquiv ≪≫ₗ
        (orientationSplittingKoszul ρ k (Finset.map_subset_map.2 h)).toLinearEquiv := by
  have key := LinearEquiv.congr_fun
    (orientationSplitting_trans_congr_orientationPiFinsetMap ρ k (f := f) h)
  have hI := (LinearEquiv.piFinsetMap ℝ E f I).finrank_eq
  have hJI := (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
    LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).finrank_eq
  ext y
  simp only [LinearEquiv.trans_apply] at key
  simp only [LinearEquiv.trans_apply, orientationSplittingKoszul_toLinearEquiv,
    LinearEquiv.smulOfUnit_apply, map_smul]
  rw [← key, hI, hJI]
  congr 1
  exact TensorProduct.map_comm _ _ _

open CategoryTheory MonoidalCategory MonoidalClosed in
/-- **The relabelling of orientation lines commutes with the inverses of their Koszul-signed
splittings**, as morphisms of `ModuleCat k`, for `I ⊆ J`. Write `M` for the identification
`k ⊗ o(∏_(α ∈ J ∖ I) E_(f α)) ≃ k ⊗ o(E_(f J ∖ f I))` along `LinearEquiv.piFinsetMap` and
`LinearEquiv.piFinsetCongr`, and `P_X` for `orientationPiFinsetMap ρ k f X`. Then `M ▷ -`,
followed by the inverse of the splitting of `k ⊗ o(E_(f J))` along `f I ⊆ f J` and by the inverse
of `P_J`, is `- ◁ P_I⁻¹` followed by the inverse of the splitting of
`k ⊗ o(∏_(α ∈ J) E_(f α))` along `I ⊆ J`. -/
theorem whiskerRight_comp_orientationSplittingKoszulIso_hom_comp_orientationPiFinsetMap_symm
    (h : I ⊆ J) :
    ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
        LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap ▷ ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I.map f, E α)) ≫
      (orientationSplittingKoszulIso ρ k (Finset.map_subset_map.2 h)).hom ≫
      ModuleCat.ofHom (orientationPiFinsetMap ρ k f J).symm.toIntertwiningMap.toLinearMap =
    ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A'), E (f α))) ◁
        ModuleCat.ofHom (orientationPiFinsetMap ρ k f I).symm.toIntertwiningMap.toLinearMap ≫
      (orientationSplittingKoszulIso (fun α ↦ ρ (f α)) k h).hom := by
  have key := orientationSplittingKoszul_trans_congr_orientationPiFinsetMap ρ k (f := f) h
  rw [orientationPiFinsetMap_toLinearEquiv ρ k f (J \ I), ← LinearEquiv.baseChange_trans,
    ← LinearEquiv.orientationModuleEquiv_trans] at key
  have key' := congrArg LinearEquiv.symm key
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm, TensorProduct.congr_symm] at key'
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
  have := LinearEquiv.congr_fun key' ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
    LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
      ℤ k _ _ x ⊗ₜ y)
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply]
    at this
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_ofHom, LinearMap.comp_apply,
    orientationSplittingKoszulIso_hom_hom, LinearEquiv.coe_toLinearMap]
  exact this.symm

open CategoryTheory MonoidalCategory MonoidalClosed in
/-- **The relabelling of orientation lines commutes with the curried twists by their
Koszul-signed splittings**, for sheaves of `k`-modules on a site and `I ⊆ J`. With `M` and `P_X`
as in `whiskerRight_comp_orientationSplittingKoszulIso_hom_comp_orientationPiFinsetMap_symm`, for
a sheaf `G`: the change of the twisting line along `P_J⁻¹`, the twist along the inverse of the
splitting along `f I ⊆ f J`, the currying `Sheaf.sheafComposeIhomTensorIso`, and, inside the
outer twist, the change of the inner twisting line along `M`, agree with the twist along the
inverse of the splitting along `I ⊆ J`, the currying, and the change of the outer twisting line
along `P_I⁻¹`. -/
theorem sheafCompose_map_pre_orientationPiFinsetMap_comp_sheafComposeIhomTensorIso_hom_eq
    {C : Type u} [Category.{v} C] (T : GrothendieckTopology C)
    (h : I ⊆ J) (G : Sheaf T (ModuleCat.{w} k)) :
    (sheafCompose_map T (pre (ModuleCat.ofHom
        (orientationPiFinsetMap ρ k f J).symm.toIntertwiningMap.toLinearMap))).app G ≫
      (sheafCompose_map T (pre (orientationSplittingKoszulIso ρ k
        (Finset.map_subset_map.2 h)).hom)).app G ≫
      (Sheaf.sheafComposeIhomTensorIso
        (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J.map f \ I.map f : Finset A), E α)))
        (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I.map f, E α)))).hom.app G ≫
      (sheafCompose T 𝕆ₑ[k, E] (I.map f)).map
        ((sheafCompose_map T (pre (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app G) =
    (sheafCompose_map T (pre (orientationSplittingKoszulIso (fun α ↦ ρ (f α)) k h).hom)).app G ≫
      (Sheaf.sheafComposeIhomTensorIso
        (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A'), E (f α))))
        (ModuleCat.of k (k ⊗[ℤ] orientationModule (∀ α : I, E (f α))))).hom.app G ≫
      (sheafCompose_map T (pre (ModuleCat.ofHom
        (orientationPiFinsetMap ρ k f I).symm.toIntertwiningMap.toLinearMap))).app
        ((sheafCompose T (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A'), E (f α)))))).obj G) :=
  Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_comp_eq _ _ _ _ _
    (whiskerRight_comp_orientationSplittingKoszulIso_hom_comp_orientationPiFinsetMap_symm ρ k h) G

end Representation
