/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Action
import SymplecticGeometry.Topology.Sheaves.Equivariant.TwistPullback

/-!
# Equivariance of the comparison of orientation sheaves over the regular zeros

For `I ⊆ J`, the group `Γ_J` acts on the part `W_IJ = regZeroSetSlice h` of the regular zero set
`Z_J` that lies in the slice over `X_I^reg`, by the restriction of its action on `Z_J`
(`TauCeti.ImplicitAtlasWithBoundary.mapsTo_restrictAction_regZeroSetSlice`), and the footprint
map `ψ_IJ : W_IJ → Z_I` intertwines this action with the action of `Γ_I` through the restriction
`Γ_J → Γ_I` (`TauCeti.ImplicitAtlasWithBoundary.ofHom_regZeroSetSliceFootprint_restrictAction`);
so does the inclusion of `W_IJ` in the slice of `X_J^reg` over `X_I^reg`, with the action of `Γ_J`
on both (`TauCeti.ImplicitAtlasWithBoundary.ofHom_regZeroSetSliceInclusion_restrictAction`).
This file shows that the comparison isomorphisms of
`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf` are `Γ_J`-equivariant
(`SymplecticGeometry.EquivariantStructure.IsHom`):

* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetSliceNormalOrientationIso_hom`: the slice
  comparison `regZeroSetSliceNormalOrientationIso`, from the restriction to `W_IJ` of the
  orientation sheaf of `X_J^reg`, twisted by `k ⊗ o(E_(J∖I))` with `Γ_J` acting through
  `Γ_J → Γ_(J∖I)`, to the pullback along `ψ_IJ` of the restriction to `Z_I` of the orientation
  sheaf of `X_I^reg`, with `Γ_J` acting through `Γ_J → Γ_I`;
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetSliceOrientationIso_hom`: the isomorphism
  `regZeroSetSliceOrientationIso`, from the restriction to `W_IJ` of the `Γ_J`-equivariant sheaf
  `regZeroSetOrientationEquivariantStructure 𝒜 k J` to the pullback along `ψ_IJ` of the one at
  `I`, restricted along `Γ_J → Γ_I`.

Both follow the definitions of the isomorphisms step by step, composing the equivariance of each
step (`SymplecticGeometry.EquivariantStructure.IsHom.comp`): the identifications of iterated
pullbacks (`SymplecticGeometry.EquivariantStructure.IsHom.pullbackCompIsoOfEq_hom_app_of_eq` and
its inverse), the moves of a twist past a pullback
(`SymplecticGeometry.EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist` and
its inverse), the signed splitting `Representation.orientationSplittingKoszul`, an equivalence of
representations of `Γ_J`
(`SymplecticGeometry.EquivariantStructure.isHom_twist_sheafComposeMapIso_hom_app`), the
currying (`SymplecticGeometry.EquivariantStructure.isHom_twist_sheafComposeIhomTensorIso_hom_app`),
the slice isomorphism for the normal coordinate `s_(J∖I)`
(`SymplecticGeometry.IsNormalCoordinate.isHom_sliceOrientationSheafIso_hom`), and the isomorphism
along the local homeomorphism `regLocusSliceFootprint h`
(`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`). The normal
coordinate `s_(J∖I)` is `Γ_J`-equivariant by `TauCeti.ImplicitAtlas.Core.kuranishiSdiff_act`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 (the implicit atlas, its charts and the slices) and Definition A.6.2 (the
  orientation sheaf).
-/

public section

open CategoryTheory TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- The footprint map `W_IJ → Z_I` intertwines the action of `g ∈ Γ_J` on `W_IJ` with that of its
restriction to `Γ_I` on `Z_I`, as maps of `TopCat`. -/
theorem ofHom_regZeroSetSliceFootprint_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α) (x : TopCat.of (𝒜.regZeroSetSlice h)) :
    ofHom (𝒜.regZeroSetSliceFootprint h)
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J))
          (𝒜.regZeroSetSlice h) (𝒜.mapsTo_restrictAction_regZeroSetSlice h) g x) =
      ((restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).comp (Finset.restrict₂MonoidHom Γ h)) g
        (ofHom (𝒜.regZeroSetSliceFootprint h) x) := by
  rw [ConcreteCategory.hom_ofHom, MonoidHom.comp_apply, Finset.coe_restrict₂MonoidHom,
    ← 𝒜.regZeroSetSliceFootprint_restrictAction h g x]
  exact congrArg _ (Subtype.ext (restrictAction_apply_coe (Y := TopCat.of (𝒜.regZeroSet J)) _ _ _
    g x))

/-- The inclusion `W_IJ → regLocusSlice h` intertwines the actions of `Γ_J` on `W_IJ` and on the
slice of `X_J^reg` over `X_I^reg`, both restricted from its action on `X_J^reg`, as maps of
`TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α) (x : TopCat.of (𝒜.regZeroSetSlice h)) :
    ofHom (𝒜.regZeroSetSliceInclusion h)
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J))
          (𝒜.regZeroSetSlice h) (𝒜.mapsTo_restrictAction_regZeroSetSlice h) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h) g (ofHom (𝒜.regZeroSetSliceInclusion h) x) :=
  Subtype.ext <| by
    simp only [ConcreteCategory.hom_ofHom, coe_regZeroSetSliceInclusion_apply,
      restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus J)),
      restrictAction_apply_coe (Y := TopCat.of (𝒜.regZeroSet J))]

/-- **The slice comparison over the regular zeros is `Γ_J`-equivariant**, for `I ⊆ J`: the
isomorphism `regZeroSetSliceNormalOrientationIso` intertwines the action of `Γ_J` on the
restriction to `W_IJ` of the orientation sheaf of `X_J^reg`, twisted by `k ⊗ o(E_(J∖I))` with
`Γ_J` acting through the restriction `Γ_J → Γ_(J∖I)`, with its action on the pullback along the
footprint map `ψ_IJ : W_IJ → Z_I` of the restriction to `Z_I` of the orientation sheaf of
`X_I^reg`, on which `Γ_J` acts through the restriction `Γ_J → Γ_I`. -/
theorem isHom_regZeroSetSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    EquivariantStructure.IsHom
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k J).restrict (𝒜.regZeroSet J)
          (𝒜.mapsTo_regLocusAct_regZeroSet J)).restrict (𝒜.regZeroSetSlice h)
          (𝒜.mapsTo_restrictAction_regZeroSetSlice h)).twist
        (((Representation.externalPi fun α : (J \ I : Finset A) ↦ ρ α).orientation.baseChange
          k).comp (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset)))
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap (Finset.restrict₂MonoidHom Γ h)).pullback
        (ofHom (𝒜.regZeroSetSliceFootprint h))
        (𝒜.ofHom_regZeroSetSliceFootprint_restrictAction h))
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have hr := 𝒜.ofHom_regZeroSetSliceInclusion_restrictAction h
  have hψC : ∀ g x, 𝒜.regLocusSliceFootprint h
      (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h) g x) =
      𝒜.regLocusAct I (Finset.restrict₂MonoidHom Γ h g) (𝒜.regLocusSliceFootprint h x) :=
    fun g x ↦ by
      rw [Finset.coe_restrict₂MonoidHom, ← regLocusSliceFootprint_regLocusAct]
      exact congrArg _ (Subtype.ext (restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus J)) _ _ _
        g x))
  -- The middle of the composite, on the slice of `X_J^reg` over `X_I^reg`: the slice isomorphism
  -- for the normal coordinate `s_(J∖I)`, then the inverse of the isomorphism along the local
  -- homeomorphism `regLocusSliceFootprint h`, pulled back to `W_IJ`.
  have hS := (𝒜.isNormalCoordinate_regLocusSlice h).isHom_sliceOrientationSheafIso_hom k
    (𝒜.regLocusAct J) (𝒜.mapsTo_regLocusAct_regLocusSlice h) _ fun g y ↦ by
      rw [𝒜.coe_regLocusAct_apply]
      exact 𝒜.kuranishiSdiff_act I J g y
  have hL := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) _ (𝒜.regLocusAct I)
    (Finset.restrict₂MonoidHom Γ h) (𝒜.regLocusSliceFootprint h)
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h) hψC
  have hM := (hS.comp (EquivariantStructure.IsHom.inv hL)).pullback _ hr
  rw [Representation.orientation_comp, Representation.baseChange_comp] at hM
  -- The identifications of iterated pullbacks at the two ends: first from `W_IJ → Z_J → X_J^reg`
  -- to `W_IJ → regLocusSlice h → X_J^reg`, last from `W_IJ → regLocusSlice h → X_I^reg` to
  -- `W_IJ → Z_I → X_I^reg`.
  have hzJ := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
    (𝒜.regZeroSet J) (𝒜.mapsTo_regLocusAct_regZeroSet J)
  have hw := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
    (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
      (𝒜.mapsTo_regLocusAct_regZeroSet J)) (𝒜.regZeroSetSlice h)
    (𝒜.mapsTo_restrictAction_regZeroSetSlice h)
  have hc := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
    (𝒜.regLocusSlice h) (𝒜.mapsTo_regLocusAct_regLocusSlice h)
  have hzI := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
    (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)
  have h1 := (EquivariantStructure.IsHom.pullbackCompIsoOfEq_hom_app_of_eq
      (e'' := orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)) (𝒜.regLocusAct J))
      (π := MonoidHom.id _) (π' := MonoidHom.id _) hw hzJ
      (EquivariantStructure.comp_apply_eq_comp_comp_apply _ _ _ _ hr hc)
      (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp h)).comp
    (EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app
      (e'' := orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)) (𝒜.regLocusAct J))
      (π := MonoidHom.id _) (π' := MonoidHom.id _) hr hc)
  simp only [EquivariantStructure.comap_id] at h1
  have h4 := EquivariantStructure.IsHom.pullbackCompIsoOfEq_hom_app
    (e'' := orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I))
    (π := MonoidHom.id _) (π' := Finset.restrict₂MonoidHom Γ h) hr hψC
  simp only [EquivariantStructure.comap_id] at h4
  have h5 := EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq
    (e'' := orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I))
    (π := Finset.restrict₂MonoidHom Γ h) (π' := MonoidHom.id _)
    (𝒜.ofHom_regZeroSetSliceFootprint_restrictAction h) hzI
    (EquivariantStructure.comp_apply_eq_comp_comp_apply (MonoidHom.id _)
      (Finset.restrict₂MonoidHom Γ h) _ _ hr hψC)
    (𝒜.ofHom_regZeroSetSliceFootprint_comp h)
  simp only [EquivariantStructure.comap_id] at h5
  -- Unfold the isomorphism into its steps and compose their equivariance: the identification
  -- `h1`, the move of the twist past the pullback to `W_IJ`, the middle `hM`, then `h4` and `h5`.
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regZeroSetSliceNormalOrientationIso_def]
  simp only [EquivariantStructure.restrict_def] at hM ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    regLocusSliceNormalOrientationIso_hom]
  exact (h1.twist _).comp ((EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist _ _
    hr).comp (hM.comp (h4.comp h5)))

/-- **The comparison of the twisted orientation sheaves over the regular zeros is
`Γ_J`-equivariant**, for `I ⊆ J`: the isomorphism `regZeroSetSliceOrientationIso` intertwines the
action of `Γ_J` on the restriction to `W_IJ` of the sheaf `o_(X_J^reg) ⊗ o_(E_J)^∨` of
`regZeroSetOrientationEquivariantStructure` with its action on the pullback along the footprint
map `ψ_IJ : W_IJ → Z_I` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨`, on which `Γ_J` acts through the
restriction `Γ_J → Γ_I`. Neither local orientability nor the invertibility of the orders of the
groups `Γ_α` is assumed. -/
theorem isHom_regZeroSetSliceOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict (𝒜.regZeroSetSlice h)
        (𝒜.mapsTo_restrictAction_regZeroSetSlice h))
      (((𝒜.regZeroSetOrientationEquivariantStructure k I).comap
          (Finset.restrict₂MonoidHom Γ h)).pullback
        (ofHom (𝒜.regZeroSetSliceFootprint h))
        (𝒜.ofHom_regZeroSetSliceFootprint_restrictAction h))
      (𝒜.regZeroSetSliceOrientationIso k h).hom := by
  have hw := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
    (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
      (𝒜.mapsTo_regLocusAct_regZeroSet J)) (𝒜.regZeroSetSlice h)
    (𝒜.mapsTo_restrictAction_regZeroSetSlice h)
  have hN := (𝒜.isHom_regZeroSetSliceNormalOrientationIso_hom k h).twist
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h))
  simp only [EquivariantStructure.restrict_def] at hN
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist
    (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
      (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap (Finset.restrict₂MonoidHom Γ h))
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h))
    (𝒜.ofHom_regZeroSetSliceFootprint_restrictAction h)
  rw [← EquivariantStructure.comap_twist, EquivariantStructure.restrict_def] at hT
  have hD : (𝒜.regZeroSetSliceOrientationIso k h).hom =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).hom.app _ ≫
        (sheafComposeMapIso _ (MonoidalClosed.internalHom.mapIso
          (Representation.orientationSplittingKoszul ρ k h).symm.toLinearEquiv.toModuleIso.op)
          ).hom.app _ ≫
        (Sheaf.sheafComposeIhomTensorIso
          (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
          (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜.regZeroSetSliceFootprint h))).inv.app (𝒜.regZeroSetOrientationSheaf k I) := by
    rw [regZeroSetSliceOrientationIso_def]
    -- `Iso.trans_hom` cannot be rewritten: the composite is formed only up to the identification
    -- of `ModuleCat.of k (L₁ ⊗[k] L₂)` with the monoidal product of `L₁` and `L₂`
    rfl
  rw [hD]
  rw [EquivariantStructure.restrict_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetOrientationEquivariantStructure_def, EquivariantStructure.restrict_def,
    EquivariantStructure.restrict_def]
  refine (EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist _
      ((Representation.externalPi fun α : J ↦ ρ α).orientation.baseChange k) _).comp ?_
  have hU := EquivariantStructure.isHom_twist_sheafComposeMapIso_hom_app
    (L₁ := (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)) ⊗[k]
      (k ⊗[ℤ] orientationModule ((α : I) → E α)))
    (L₂ := k ⊗[ℤ] orientationModule ((α : J) → E α))
    (((𝒜.regLocusOrientationSheafEquivariantStructure k J).restrict (𝒜.regZeroSet J)
      (𝒜.mapsTo_regLocusAct_regZeroSet J)).pullback _ hw)
    (Representation.orientationSplittingKoszul ρ k h).symm
  rw [EquivariantStructure.restrict_def] at hU
  refine hU.comp ((EquivariantStructure.isHom_twist_sheafComposeIhomTensorIso_hom_app _ _ _).comp
    (hN.comp hT))

end TauCeti.ImplicitAtlasWithBoundary

end
