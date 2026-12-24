/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.FootprintOverlap
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceEquivariant

/-!
# The comparison of the twisted orientation sheaves over `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`. Write `Z_I`, `Z_J` for the regular zero
sets, `φ_I`, `φ_J` for their footprint maps onto the regular footprints `V_I`, `V_J`, `U_I` and
`U_J` for the opens `footprintInter I J` of `V_I` and `footprintInter J I` of `V_J` (both are
`V_I ∩ V_J`), and `p : φ_J⁻¹ U_J → φ_I⁻¹ U_I` for the footprint map
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapHom h` between their preimages. Write `𝓕_I`
for the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure`.

This file moves the isomorphism `regZeroSetSliceOrientationIso h : w^* 𝓕_J ≅ ψ^* 𝓕_I` on the part
`W_IJ = regZeroSetSlice h` of `Z_J` (with `w : W_IJ → Z_J` the inclusion and `ψ` the footprint
map `W_IJ → Z_I`) to the preimage `φ_J⁻¹ U_J`, which has the same points as `W_IJ`
(`regZeroSetOverlap_eq_regZeroSetSlice`). The result compares the restrictions of `𝓕_J` and `𝓕_I`
to the preimages of `V_I ∩ V_J`, written as
`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` writes them.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInclusion h`: the inclusion
  `j : φ_J⁻¹ U_J → W_IJ`, with the squares `j ≫ w = (φ_J⁻¹ U_J → Z_J)`
  (`regZeroSetOverlapInclusion_comp_ofHom_subtypeVal`) and `j ≫ ψ = p ≫ (φ_I⁻¹ U_I → Z_I)`
  (`regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint`), and its equivariance
  `regZeroSetOverlapInclusion_restrictAction`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapOrientationIso h`: the isomorphism from
  the restriction of `𝓕_J` to `φ_J⁻¹ U_J` to the pullback along `p` of the restriction of `𝓕_I`
  to `φ_I⁻¹ U_I`, the pullback along `j` of `regZeroSetSliceOrientationIso h` between the
  identifications of iterated pullbacks for the two squares
  (`regZeroSetOverlapOrientationIso_def`).
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOverlapOrientationIso_hom`: it is
  `Γ_J`-equivariant, with `Γ_J` acting on the target through the restriction `Γ_J → Γ_I`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 (the implicit atlas, its charts and the slices) and Definition A.6.2 (the
  orientation sheaf).
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry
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

/-- For `I ⊆ J`, the preimage of `U_J = V_J ∩ V_I` under the footprint map `φ_J : Z_J → V_J` is
the part `W_IJ = regZeroSetSlice h` of `Z_J` over the regular locus of `X_I`. -/
theorem coe_map_footprintInter_eq_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
      Set (𝒜.regZeroSet J)) = 𝒜.regZeroSetSlice h :=
  (𝒜.coe_map_footprintInter J I).trans (𝒜.regZeroSetOverlap_eq_regZeroSetSlice h)

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J = V_J ∩ V_I` in `Z_J` into the part
`W_IJ = regZeroSetSlice h` of `Z_J`, as a morphism of `TopCat`; the two sets have the same
points (`coe_map_footprintInter_eq_regZeroSetSlice`). -/
def regZeroSetOverlapInclusion {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of (𝒜.regZeroSetSlice h) :=
  ofHom (ContinuousMap.inclusion (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset)

theorem regZeroSetOverlapInclusion_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h =
      ofHom (ContinuousMap.inclusion (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset) :=
  (rfl)

/-- The inclusion `regZeroSetOverlapInclusion h` keeps each point of `Z_J`. -/
@[simp]
theorem coe_regZeroSetOverlapInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapInclusion h x : 𝒜.regZeroSet J) = x :=
  (rfl)

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ`, followed by the inclusion of
`W_IJ` into `Z_J`, is the inclusion of the preimage of `U_J` into `Z_J`. -/
theorem regZeroSetOverlapInclusion_comp_ofHom_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) =
      ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
          Set (𝒜.regZeroSet J))) := by
  rw [regZeroSetOverlapInclusion_def, ← ofHom_comp, ContinuousMap.subtypeVal_comp_inclusion]

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ`, followed by the footprint map
`ψ_IJ : W_IJ → Z_I`, is the footprint map `regZeroSetOverlapHom h` onto the preimage of `U_I`,
followed by the inclusion of that preimage into `Z_I`. -/
theorem regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      𝒜.regZeroSetOverlapHom h ≫ ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))) := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    ConcreteCategory.hom_ofHom, ContinuousMap.subtypeVal_apply, coe_regZeroSetOverlapHom_apply,
    coe_regZeroSetOverlapFootprint_apply]
  exact congrArg _ (congrArg _ (congrArg _
    (Subtype.ext (𝒜.coe_regZeroSetOverlapInclusion_apply h x))))

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ` intertwines the actions of
`Γ_J` on both, restricted from its action on `Z_J`. -/
theorem regZeroSetOverlapInclusion_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapInclusion h
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)) g x) =
      ((restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J))
          (𝒜.regZeroSetSlice h) (𝒜.mapsTo_restrictAction_regZeroSetSlice h)).comp
        (MonoidHom.id _)) g (𝒜.regZeroSetOverlapInclusion h x) := by
  refine Subtype.ext ?_
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, restrictAction_apply_coe,
    coe_regZeroSetOverlapInclusion_apply, coe_regZeroSetOverlapInclusion_apply,
    restrictAction_apply_coe]

variable (k : Type w) [CommRing k]

/-- **The comparison of the twisted orientation sheaves over `V_I ∩ V_J`**, for `I ⊆ J`. With
`𝓕_I` the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` of `regZeroSetOrientationEquivariantStructure`,
`U_I = footprintInter I J`, `U_J = footprintInter J I` and `p = regZeroSetOverlapHom h`, this is
the isomorphism from the restriction of `𝓕_J` to the preimage `φ_J⁻¹ U_J` to the pullback along
`p : φ_J⁻¹ U_J → φ_I⁻¹ U_I` of the restriction of `𝓕_I` to `φ_I⁻¹ U_I`. It is the composite
(`regZeroSetOverlapOrientationIso_def`) of

* the identification of the restriction to `φ_J⁻¹ U_J` with the pullback along the inclusion
  `j = regZeroSetOverlapInclusion h` of the restriction to `W_IJ` (Tau Ceti's
  `TopCat.Sheaf.pullbackCompIsoOfEq`);
* the pullback along `j` of `regZeroSetSliceOrientationIso h`;
* the identification of the pullback along `j` of the pullback along `ψ_IJ` with the pullback
  along `p` of the restriction to `φ_I⁻¹ U_I` (`TopCat.Sheaf.pullbackCompIsoOfComm`, for the
  square `regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is
assumed. -/
noncomputable def regZeroSetOverlapOrientationIso {I J : Finset A} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
          Set (𝒜.regZeroSet J))))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≅
      (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).obj
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))) :=
  (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)).symm.app _ ≪≫
    (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapInclusion h)).mapIso
      (𝒜.regZeroSetSliceOrientationIso k h) ≪≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h)).app _

theorem regZeroSetOverlapOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapOrientationIso k h =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapInclusion h)).mapIso
          (𝒜.regZeroSetSliceOrientationIso k h) ≪≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h)).app _ :=
  (rfl)

/-- The forward map of `regZeroSetOverlapOrientationIso`, as the composite of the forward maps of
the steps of `regZeroSetOverlapOrientationIso_def`. -/
theorem regZeroSetOverlapOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetOverlapOrientationIso k h).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapInclusion h)).map
          (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h)).hom.app _ := by
  rw [regZeroSetOverlapOrientationIso_def]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]

/-- **The comparison of the twisted orientation sheaves over `V_I ∩ V_J` is
`Γ_J`-equivariant**, for `I ⊆ J`: the isomorphism `regZeroSetOverlapOrientationIso` intertwines
the action of `Γ_J` on the restriction to the preimage `φ_J⁻¹ U_J` of the sheaf
`o_(X_J^reg) ⊗ o_(E_J)^∨` of `regZeroSetOrientationEquivariantStructure` with its action on the
pullback along `regZeroSetOverlapHom h` of the restriction to `φ_I⁻¹ U_I` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨`, on which `Γ_J` acts through the restriction `Γ_J → Γ_I`. The actions
on the preimages are restricted along `TopCat.mapsTo_map_obj_of_apply_eq`. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. -/
theorem isHom_regZeroSetOverlapOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
          (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)))
      ((((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))).comap
          (Finset.restrict₂MonoidHom Γ h)).pullback
        (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h))
      (𝒜.regZeroSetOverlapOrientationIso k h).hom := by
  have hj := 𝒜.regZeroSetOverlapInclusion_restrictAction h
  have hw := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
    (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
      (𝒜.mapsTo_regLocusAct_regZeroSet J)) (𝒜.regZeroSetSlice h)
    (𝒜.mapsTo_restrictAction_regZeroSetSlice h)
  -- the identification of the restriction to `φ_J⁻¹ U_J` with the pullback along `j` of the
  -- restriction to `W_IJ`
  have h1 := EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq
    (e'' := 𝒜.regZeroSetOrientationEquivariantStructure k J)
    (π := MonoidHom.id _) (π' := MonoidHom.id _) hj hw
    (ofHom_subtypeVal_restrictAction _ _ _)
    (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)
  simp only [MonoidHom.comp_id, EquivariantStructure.comap_id] at h1
  -- the pullback along `j` of the equivariance of `regZeroSetSliceOrientationIso`
  have h2 := (𝒜.isHom_regZeroSetSliceOrientationIso_hom k h).pullback _ hj
  rw [EquivariantStructure.restrict_def] at h2
  -- the identification for the square `j ≫ ψ_IJ = p ≫ (φ_I⁻¹ U_I → Z_I)`
  have h3 := EquivariantStructure.IsHom.pullbackCompIsoOfComm_hom_app
    (e'' := 𝒜.regZeroSetOrientationEquivariantStructure k I)
    (πf := MonoidHom.id _) (πg := Finset.restrict₂MonoidHom Γ h)
    (πf' := Finset.restrict₂MonoidHom Γ h) (πg' := MonoidHom.id _) hj
    (𝒜.ofHom_regZeroSetSliceFootprint_restrictAction h) (𝒜.regZeroSetOverlapHom_restrictAction h)
    (ofHom_subtypeVal_restrictAction _ _ _)
    (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h)
    (by rw [MonoidHom.comp_id, MonoidHom.id_comp])
  simp only [EquivariantStructure.comap_id] at h3
  rw [regZeroSetOverlapOrientationIso_hom, EquivariantStructure.restrict_def,
    EquivariantStructure.restrict_def]
  exact h1.comp (h2.comp h3)

end TauCeti.ImplicitAtlasWithBoundary

end
