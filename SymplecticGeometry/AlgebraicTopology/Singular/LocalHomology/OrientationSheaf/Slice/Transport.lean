/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
import SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic

/-!
# The slice isomorphism of sheaves under maps linear in the normal coordinate

Let `ν : T → F` be a normal coordinate of the slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `C` charted by
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`. Write `i : C → T` for the inclusion,
`Λ = k ⊗ o_F` and `Hom(Λ, -)` for the twist, so that
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` is an isomorphism
`Hom(Λ, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I'`. Let `φ : T ≃ₜ T` map `C` onto
`C`, with restriction `φ_C : C ≃ₜ C`, and let `L : F ≃L[ℝ] F` satisfy `ν (φ t) = L (ν t)`.

This file shows that the slice isomorphism intertwines the transports along `φ_C`: on its target,
the transport `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph` of the orientation
sheaf of `C` along `φ_C`; on its source, the transport made of the identification of
`(φ_C)_* i^*` with `i^* φ_*` (`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`, for the square
`i ∘ φ_C = φ ∘ i`), the transport of the orientation sheaf of `T` along `φ`, and the action of
`L` on `Λ`, the base change of Tau Ceti's `LinearEquiv.orientationModuleEquiv`, which is
multiplication by the sign of `det L`. The pushforwards along `φ` and `φ_C` are taken along
`(TopCat.isoOfHomeo φ).hom` and `(TopCat.isoOfHomeo φ_C).hom`, the form in which these transports
are stated.

* `sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom`:
  the square, written with the base change morphism, so that no inverse appears;
* `pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfHomeomorph`:
  the same with the base change isomorphism inverted, as the pushforward along `φ_C` of the
  slice isomorphism followed by the transport of the target.

Both sides are morphisms into `orientationSheaf k C I'`, so `orientationSheaf_hom_ext` reduces the
statement to the stalks at the points `(TopCat.isoOfHomeo φ_C).hom x` of the manifold interior of
`C`, the spelling of the point at which the stalk lemmas of the transports are stated. There
`stalkFunctor_map_sliceOrientationSheafIso_hom` reads the slice isomorphism at `x` and at that point
through `Module.Invertible.linearMapEquivOfEquivTensor` and the stalk isomorphisms
`orientationSheafStalkEquiv`, and the stalk form
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply` gives the
square for these at `φ_C x` (`linearMapEquivOfEquivTensor_orientationSheafStalkEquiv_homeomorph`),
which an `eqToHom` between the stalks at the two points carries to the point above. The other
steps are read on stalks by
`TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app` (the base change morphism),
`TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply`
(the twisted base change morphism followed by the twist moved past the pushforward),
`TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply` (the action
of `L` through the twist), and
`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`
(the transports).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice, and the equivariance of those isomorphisms) and Definition A.6.2 (the orientation
  sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice under a map linear in the normal coordinate, on linear
maps.** Let `φ`, `φ_C` and `L` be as in `orientationSheafStalkEquiv_homeomorph_apply`, let `x` be a
point of the manifold interior of `C`, and let `g : k ⊗ o_F → (orientationSheaf k T I)_x` be
linear. Then `Module.Invertible.linearMapEquivOfEquivTensor`, through the stalk isomorphism
`orientationSheafStalkEquiv` at `φ_C x`, sends the linear map `ψ ∘ g ∘ L_*⁻¹` to the image under
the stalk isomorphism of `φ_C` of the element that it attaches to `g` at `x`; here `ψ` is the
stalk isomorphism of `φ` at `x` and `L_*` is the action of `L` on `k ⊗ o_F`, the base change of
Tau Ceti's `LinearEquiv.orientationModuleEquiv`. -/
theorem linearMapEquivOfEquivTensor_orientationSheafStalkEquiv_homeomorph [ChartedSpace H' C]
    (h : IsNormalCoordinate I I' ν C)
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y))
    (x : C) (hxT : (x : T) ∈ I.interior T) (hxC : x ∈ I'.interior C)
    (g : k ⊗[ℤ] orientationModule F →ₗ[k] (orientationSheaf k T I).presheaf.stalk (x : T)) :
    Module.Invertible.linearMapEquivOfEquivTensor
        (h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
          (φ.isLocalHomeomorph.mapsTo_modelWithCorners_interior I I rfl hxT)
          ((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mapsTo_modelWithCorners_interior
            I' I' rfl hxC))
        ((orientationSheafStalkIsoOfHomeomorph k I I φ x).hom.hom ∘ₗ g ∘ₗ
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) =
      (orientationSheafStalkIsoOfHomeomorph k I' I' (φ.subtype (fun y ↦ (hC y).symm)) x).hom.hom
        (Module.Invertible.linearMapEquivOfEquivTensor
          (h.orientationSheafStalkEquiv k x hxT hxC) g) := by
  refine (LinearEquiv.eq_symm_apply _).1 (LinearMap.ext fun m ↦ ?_)
  refine Eq.trans ?_ (Module.Invertible.linearMapEquivOfEquivTensor_symm_apply
    (h.orientationSheafStalkEquiv k (φ.subtype (fun y ↦ (hC y).symm) x)
      (φ.isLocalHomeomorph.mapsTo_modelWithCorners_interior I I rfl hxT)
      ((φ.subtype (fun y ↦ (hC y).symm)).isLocalHomeomorph.mapsTo_modelWithCorners_interior
        I' I' rfl hxC)) _ m).symm
  rw [LinearEquiv.eq_symm_apply]
  refine (h.orientationSheafStalkEquiv_homeomorph_apply k φ hC L hν x hxT hxC _).trans ?_
  refine (congrArg (TensorProduct.map _ _) (Module.Invertible.apply_linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k x hxT hxC) g _)).trans ?_
  rw [TensorProduct.map_tmul]
  exact congrArg (· ⊗ₜ _) (LinearEquiv.apply_symm_apply _ m)

/-- The base change morphism of the square `i ∘ φ_C = φ ∘ i`, on the stalks at
`p = (TopCat.isoOfHomeo φ_C).hom x`, followed by the stalk isomorphism of `φ` at `x` and the
identification of the stalks at `φ x` and at `p`, is the stalk map at `p` of the transport of `φ`
on `T`, read through `TopCat.Sheaf.stalkPullbackIso` on both sides. -/
private theorem
    stalkPullbackIso_inv_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (x : C) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom).obj
          (orientationSheaf k T I))
        ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom x)).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C)
            ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom x))).map
        (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom.hom =
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom x)).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
          (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
          (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app
            (orientationSheaf k T I)).hom ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)).presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom x ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) x).inv ≫
      (orientationSheafStalkIsoOfHomeomorph k I I φ x).hom ≫
      eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk (by simp)) := by
  have hb := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app_assoc
    (ModuleCat.{w} k) (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
    (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
    (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
      (φ.subtype (fun y ↦ (hC y).symm))).hom)
    (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl (orientationSheaf k T I) x
    ((orientationSheafStalkIsoOfHomeomorph k I I φ x).hom ≫
      eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk (by simp :
        φ x = TopCat.ofHom (ContinuousMap.subtypeVal C)
          ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom x))))
  refine Eq.trans ?_ hb.symm
  refine whisker_eq _ ?_
  have hS := stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    k I I φ (𝟙 _) x
  have e₂ : (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom x =
      TopCat.ofHom (ContinuousMap.subtypeVal C)
        ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom x) := by
    simp
  simp only [CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom] at hS
  -- the identification of the stalks at `φ x` and at `p` splits through the point
  -- `(TopCat.isoOfHomeo φ).hom x` at which `hS` is stated; the part from that point to `p` is
  -- moved before the stalk map, where it meets the identification that `hb` begins with
  refine Eq.trans ?_ (whisker_eq _ ((eq_whisker hS
    (eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk e₂))).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
        (whisker_eq _ (eqToHom_trans _ _)))))))))
  rw [TopCat.Presheaf.eqToHom_congrArg_stalk _ e₂,
    ← TopCat.Presheaf.stalkSpecializes_stalkFunctor_map]
  refine Eq.trans ?_ (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).symm
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, Category.id_comp]

/-- The second path of the square, on the stalks at `p = (TopCat.isoOfHomeo φ_C).hom x`, with germs
of `Hom(Λ, -)` read as linear maps through `TopCat.Presheaf.stalkCompIso` and composed with the
inverse of `TopCat.Sheaf.stalkPullbackIso`, so that they land in the stalk of
`orientationSheaf k T I`: for a germ `t` of `Hom(Λ, i^* φ_* (orientationSheaf k T I))` at `p` and
an endomorphism `u` of `Λ`, the twisted pullback of the transport of `φ`, followed by
precomposition with `u`, sends `t` to the linear map `u`, then that of `t`, the base change
morphism on stalks, `TopCat.Presheaf.stalkPushforward`, the inverse of
`TopCat.Sheaf.stalkPullbackIso` at `x`, the stalk isomorphism of `φ` at `x`, and the
identification of the stalks at `φ x` and at `p`. -/
private theorem stalkCompIso_hom_stalkFunctor_map_pre_comp_stalkPullbackIso_inv
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (x : C)
    (u : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶ ModuleCat.of k (k ⊗[ℤ] orientationModule F))
    (t : TopCat.Presheaf.stalk (C := ModuleCat.{w} k) (X := TopCat.of C)
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom).obj
          (orientationSheaf k T I)))).obj
      ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
        (φ.subtype (fun y ↦ (hC y).symm))).hom x)) :
    (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom x)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)).presheaf).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
            ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom x)).map
          ((sheafCompose_map _ (pre u)).app
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).hom
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
              ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
                (φ.subtype (fun y ↦ (hC y).symm))).hom x)).map
            ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
                (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom)).hom t)) ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I)
          ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom x)).inv =
      u ≫ (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom x)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
            ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
                (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom).obj
              (orientationSheaf k T I))).presheaf).hom t ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
            ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom x)).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
            (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app
              (orientationSheaf k T I)).hom ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)).presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom x ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T I) x).inv ≫
        (orientationSheafStalkIsoOfHomeomorph k I I φ x).hom ≫
        eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk (by simp)) := by
  let φC := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
    (φ.subtype (fun y ↦ (hC y).symm))).hom
  let Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  let ι := TopCat.ofHom (ContinuousMap.subtypeVal C)
  let ψ := (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom
  let g₀ := (TopCat.Presheaf.stalkCompIso (ihom Λ) (φC x)
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom).obj
        (orientationSheaf k T I))).presheaf).hom t
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have h1 := TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply
    (φC x) Λ u ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I))
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φC x)).map
      ((sheafCompose _ (ihom Λ)).map ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).map ψ)).hom t) m
  have h23 := TopCat.Sheaf.stalkPullbackIso_inv_stalkCompIso_ihom_sheafCompose_pullback_map_apply
    (L := Λ) (f := ι) ψ (φC x) t (u m)
  have h4 := ConcreteCategory.congr_hom
    (stalkPullbackIso_inv_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph k
      (I := I) φ hC x) (g₀.hom (u m))
  exact (congrArg (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I)
    (φC x)).inv.hom h1).trans (h23.trans h4)

/-- **The slice isomorphism of sheaves under a map linear in the normal coordinate.** Let
`φ : T ≃ₜ T` map `C` onto `C`, with restriction `φ_C : C ≃ₜ C`, and let `L : F ≃L[ℝ] F` satisfy
`ν (φ t) = L (ν t)`. Write `i : C → T` for the inclusion and `Hom(Λ, -)` for the twist by
`Λ = k ⊗ o_F`. Two morphisms `Hom(Λ, i^* φ_* (orientationSheaf k T I)) ⟶ orientationSheaf k C I'`
agree:

* the twist of the base change morphism `i^* φ_* ⟶ (φ_C)_* i^*` of the square `i ∘ φ_C = φ ∘ i`,
  then the identification `Hom(Λ, (φ_C)_* -) ≅ (φ_C)_* Hom(Λ, -)`, the pushforward along `φ_C` of
  `sliceOrientationSheafIso`, and the transport of `orientationSheaf k C I'` along `φ_C`;
* the twist of the pullback along `i` of the transport of `orientationSheaf k T I` along `φ`,
  then precomposition with the inverse of the action of `L` on `Λ` (the base change of Tau Ceti's
  `LinearEquiv.orientationModuleEquiv`, multiplication by the sign of `det L`), and
  `sliceOrientationSheafIso`. -/
theorem sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom
    (h : IsNormalCoordinate I I' ν C)
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y)) :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
          (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
          (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app (orientationSheaf k T I)) ≫
      (TopCat.Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
            (orientationSheaf k T I))).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPushforwardIsoOfHomeomorph k I' I' (φ.subtype (fun y ↦ (hC y).symm))).hom =
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (h.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  set φC := φ.subtype (fun y ↦ (hC y).symm)
  refine orientationSheaf_hom_ext k C I' fun y ↦ ?_
  -- the stalks are taken at the points `p = (TopCat.isoOfHomeo φ_C).hom x`, the spelling of the
  -- point at which the stalk lemmas of the transports are stated
  obtain ⟨x, hx⟩ : ∃ x : C,
      (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom x = y.val :=
    ⟨φC.symm y, by simp⟩
  have hφx : φC x = (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom x := by
    simp
  have hxC : x ∈ I'.interior C :=
    (φC.isLocalHomeomorph.mem_modelWithCorners_interior_iff I' I' rfl x).1
      ((hφx.trans hx) ▸ y.property)
  have hxT : (x : T) ∈ I.interior T := (h.mem_interior_iff _).1 hxC
  obtain ⟨y, hy⟩ := y
  subst hx
  set Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule F)
  set ι := TopCat.ofHom (ContinuousMap.subtypeVal C)
  set u := (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap
  set BC := (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
    (f' := ι) (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
    (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom)
    (f := ι) rfl).app (orientationSheaf k T I)
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  -- the stalk of the twisted pullback of `φ_* (orientationSheaf k T I)`, read as linear maps
  set g₀ := (TopCat.Presheaf.stalkCompIso (ihom Λ)
    ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom x)
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom).obj
        (orientationSheaf k T I))).presheaf).hom t
  set g := g₀ ≫ (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          ((TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom x)).map BC.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ι).obj (orientationSheaf k T I)).presheaf x ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι (orientationSheaf k T I) x).inv
  -- the second path, on the stalks at `p`
  have hP := stalkCompIso_hom_stalkFunctor_map_pre_comp_stalkPullbackIso_inv k (I := I) φ hC x
    (ModuleCat.ofHom u) t
  -- the side of `C`: the stalk map at `p` of the last three steps
  have hd := stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    k I' I' φC (h.sliceOrientationSheafIso k).hom x
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at hd
  refine (ConcreteCategory.congr_hom (whisker_eq _ hd) _).trans ?_
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h k ⟨_, hy⟩]
  refine Eq.trans ?_ (congrArg (fun f ↦ Module.Invertible.linearMapEquivOfEquivTensor
    (h.orientationSheafStalkEquiv k _ ((h.mem_interior_iff _).1 hy) hy)
    (ModuleCat.Hom.hom f)) hP).symm
  -- the passage from `p` to `φ_C x`, at which the square of the stalk isomorphisms is stated
  have key : ∀ (q : C) (hq : φC x = q) (hqT : (q : T) ∈ I.interior T) (hqC : q ∈ I'.interior C)
      (e : φ x = q)
      (G : Λ ⟶ ModuleCat.of k ((orientationSheaf k T I).presheaf.stalk (φ x))),
      Module.Invertible.linearMapEquivOfEquivTensor (h.orientationSheafStalkEquiv k q hqT hqC)
          (G ≫ eqToHom (congrArg (orientationSheaf k T I).presheaf.stalk e)).hom =
        (eqToHom (congrArg (orientationSheaf k C I').presheaf.stalk hq)).hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            (h.orientationSheafStalkEquiv k (φC x)
              (φ.isLocalHomeomorph.mapsTo_modelWithCorners_interior I I rfl hxT)
              (φC.isLocalHomeomorph.mapsTo_modelWithCorners_interior I' I' rfl hxC)) G.hom) := by
    rintro q rfl hqT hqC e G
    rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    -- `exact`: the points `φ x` and `φ_C x` of `T` agree only by unfolding `Homeomorph.subtype`,
    -- so the identification of their stalks by `e` is the identity
    exact congrArg _ (congrArg ModuleCat.Hom.hom
      ((whisker_eq G (eqToHom_refl _ _)).trans (Category.comp_id G)))
  refine Eq.trans ?_ (key _ hφx _ _ (by simp [φC]) (ModuleCat.ofHom u ≫ g ≫
    (orientationSheafStalkIsoOfHomeomorph k I I φ x).hom)).symm
  refine congrArg (ModuleCat.Hom.hom
    (eqToHom (congrArg (orientationSheaf k C I').presheaf.stalk hφx))) ?_
  refine Eq.trans ?_
    (linearMapEquivOfEquivTensor_orientationSheafStalkEquiv_homeomorph k h φ hC L hν x hxT hxC
      g.hom).symm
  refine congrArg (orientationSheafStalkIsoOfHomeomorph k I' I' φC x).hom.hom ?_
  refine (stalkFunctor_map_sliceOrientationSheafIso_hom h k ⟨x, hxC⟩ _).trans ?_
  refine congrArg _ (congrArg ModuleCat.Hom.hom ?_)
  have hΛ := TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply
    Λ (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C) φC).hom BC x t
  exact (congrArg (· ≫ (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) ι
    (orientationSheaf k T I) x).inv) hΛ).trans (Category.assoc _ _ _)

/-- **The slice isomorphism intertwines the transports along `φ_C`.** With `φ`, `φ_C` and `L` as
in `sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom`: the
pushforward along `φ_C` of `sliceOrientationSheafIso`, followed by the transport of
`orientationSheaf k C I'` along `φ_C`, is the transport of the source of the slice isomorphism
along `φ_C`, followed by the slice isomorphism. That transport is the identification
`(φ_C)_* Hom(Λ, -) ≅ Hom(Λ, (φ_C)_* -)`, the twist of the inverse of the base change isomorphism
`i^* φ_* ≅ (φ_C)_* i^*` (`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`) followed by the
pullback along `i` of the transport of `orientationSheaf k T I` along `φ`, and precomposition with
the inverse of the action of `L` on `Λ`. -/
theorem pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfHomeomorph
    (h : IsNormalCoordinate I I' ν C)
    (φ : T ≃ₜ T) (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (L : F ≃L[ℝ] F) (hν : ∀ y, ν (φ y) = L (ν y)) :
    letI := h.chartedSpace
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm))).hom).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPushforwardIsoOfHomeomorph k I' I' (φ.subtype (fun y ↦ (hC y).symm))).hom =
    (TopCat.Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I))).inv ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
            (φ.subtype (fun y ↦ (hC y).symm)))
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).inv.app (orientationSheaf k T I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (h.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  -- the identification of the twisted pullback of `φ_* (orientationSheaf k T I)` with the
  -- pushforward along `φ_C` of the twisted pullback of `orientationSheaf k T I`
  let α := (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).mapIso
      ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ)
        (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm)))
        (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
        (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app (orientationSheaf k T I)) ≪≫
    TopCat.Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
          (φ.subtype (fun y ↦ (hC y).symm))).hom
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I))
  refine ((Iso.eq_inv_comp α).2 ?_).trans (b := α.inv ≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (L.toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (h.sliceOrientationSheafIso k).hom) ?_
  · have hα : α.hom = (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (i := (TopCat.isoOfHomeo (X := TopCat.of T) (Y := TopCat.of T) φ).hom)
            (i' := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal C)) rfl).app (orientationSheaf k T I)) ≫
        (TopCat.Sheaf.pushforwardSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of C)
              (φ.subtype (fun y ↦ (hC y).symm))).hom
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).hom := by
      exact congrArg (fun β ↦
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        (NatTrans.app β (orientationSheaf k T I)) ≫ _)
        (TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom (ModuleCat.{w} k) _ _ _)
    exact (eq_whisker hα _).trans ((Category.assoc _ _ _).trans
      (h.sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom k φ hC
        L hν))
  · exact (Category.assoc _ _ _).trans
      (whisker_eq _ (Functor.map_comp_assoc (sheafCompose _ _) _ _ _).symm)

end IsNormalCoordinate

end SymplecticGeometry

end
