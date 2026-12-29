/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.FootprintOverlap
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceEquivariant
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Basic
public import SymplecticGeometry.Algebra.Group.Pi.Finset
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Quotient
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.CategoryTheory.Thin

/-!
# The comparison of the orientation sheaves over `V_I ∩ V_J`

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
(`coe_map_footprintInter_eq_regZeroSetSlice`). The result compares the restrictions of `𝓕_J` and
`𝓕_I` to the preimages of `V_I ∩ V_J`, written as
`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` writes them.

Taking invariant sections, this gives the comparison of the chart orientation sheaves
`chartOrientationSheaf 𝒜 k I` and `chartOrientationSheaf 𝒜 k J` over `V_I ∩ V_J`. The two live on
the different spaces `V_I` and `V_J`; the comparison takes both to the one space `U_I`, through
the homeomorphism `f = footprintInterIso I J : U_J ≅ U_I` that keeps each point of `X`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapOrientationIso h`: the isomorphism from
  the restriction of `𝓕_J` to `φ_J⁻¹ U_J` to the pullback along `p` of the restriction of `𝓕_I`
  to `φ_I⁻¹ U_I`, the pullback along the inclusion
  `j = TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInclusion h : φ_J⁻¹ U_J → W_IJ` of
  `regZeroSetSliceOrientationIso h` between the identifications of iterated pullbacks for the
  squares `regZeroSetOverlapInclusion_comp_ofHom_subtypeVal` and
  `regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint` of `FootprintOverlap.lean`
  (`regZeroSetOverlapOrientationIso_def`).
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOverlapOrientationIso_hom`: it is
  `Γ_J`-equivariant, with `Γ_J` acting on the target through the restriction `Γ_J → Γ_I`.
  On stalks it is the map of `regZeroSetSliceOrientationIso h` at the same point of `W_IJ`
  (`stalkPullbackIso_hom_comp_stalkFunctor_map_regZeroSetOverlapOrientationIso_hom`).
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafOverlapIso h`: the isomorphism, on
  `U_I`, from the `Γ_I`-invariant sections of the pushforward of the restriction of `𝓕_I` to
  `φ_I⁻¹ U_I` to the pushforward along `f` of the `Γ_J`-invariant sections of the pushforward of
  the restriction of `𝓕_J` to `φ_J⁻¹ U_J`, induced by the quotient map `p` and the inverse of
  `regZeroSetOverlapOrientationIso h`; on sections, it pulls back along `p` and applies that
  inverse (`chartOrientationSheafOverlapIso_hom_app_apply`).
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafIso h`: the isomorphism from the
  restriction of `chartOrientationSheaf 𝒜 k I` to `U_I` to the pushforward along `f` of the
  restriction of `chartOrientationSheaf 𝒜 k J` to `U_J`, which is
  `chartOrientationSheafOverlapIso h` between the identifications of
  `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`
  (`chartOrientationSheafIso_def`). Read through those identifications it is
  `chartOrientationSheafOverlapIso h` (`chartOrientationSheafIso_hom_comp_pushforward_map`), and
  on sections it restricts an invariant section of `𝓕_I` to `φ_I⁻¹ U_I` and then acts as
  `chartOrientationSheafOverlapIso h` does
  (`coe_invariantPushforwardObjEquiv_chartOrientationSheafIso_hom_app_apply`).
* `stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafIso`:
  on germs, at a point `z` of `W_IJ` over an open `V` of `U_I`, the map of
  `regZeroSetSliceOrientationIso h` on stalks sends the germ at `w z` of the invariant section of
  `𝓕_J` given by the image of a section `s` under `chartOrientationSheafIso h` to the germ at
  `ψ z` of the invariant section of `𝓕_I` given by `s`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso h U hUI hUJ`: for an open
  `U` of `X` inside `V_I ∩ V_J`, the isomorphism between the restrictions to `U` of the
  pushforwards of `chartOrientationSheaf 𝒜 k I` and `chartOrientationSheaf 𝒜 k J` along the
  inclusions `V_I → X` and `V_J → X`, made of the components of `chartOrientationSheafIso h`
  (`chartOrientationSheafRestrictIso_hom_hom_app`). For `I ⊆ J ⊆ K` and `U` inside
  `V_I ∩ V_J ∩ V_K`, the isomorphisms of the three pairs are then between sheaves on the one
  space `U`. On germs, it is described as `chartOrientationSheafIso h` is
  (`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`).
  Its component at an open of `U` depends, up to `eqToHom`s, only on the image of that open in
  `X` (`chartOrientationSheafRestrictIso_hom_hom_app_eq_of_functor_obj_eq`): it is the comparison
  `chartOrientationSheafOpensIso h W hWI hWJ` over that image `W`, from the sections of
  `chartOrientationSheaf 𝒜 k I` over the preimage of `W` in `V_I` to those of
  `chartOrientationSheaf 𝒜 k J` over its preimage in `V_J`
  (`chartOrientationSheafRestrictIso_hom_hom_app_eq_opensIso`, `chartOrientationSheafOpensIso_hom`).
  These comparisons commute with the restriction maps along opens `W' ≤ W` of `X`
  (`chartOrientationSheafOpensIso_hom_naturality`).
* `TauCeti.ImplicitAtlasWithBoundary.IsCompatibleChartSection h t_I t_J`: global sections `t_I`
  and `t_J` of the chart sheaves whose restrictions correspond under `chartOrientationSheafIso h`,
  and `IsCompatibleChartSectionFamily t`: a family of global sections, one for each finite `I`,
  of which every nested pair is such.
* `chartOrientationSheafRestrictIso_hom_hom_app_res_of_isCompatibleChartSection`: for compatible
  global sections `t_I` and `t_J`, `chartOrientationSheafRestrictIso h U hUI hUJ` sends the
  section over each open of `U` given by `t_I` to the one given by `t_J`; on an open `W` of `X`
  itself, `chartOrientationSheafOpensIso h W hWI hWJ` sends the restriction of `t_I` to that of
  `t_J` (`chartOrientationSheafOpensIso_hom_res_of_isCompatibleChartSection`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space) and 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`, here over `V_I ∩ V_J`), and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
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
        (𝒜.regZeroSetTwistedOrientationSheaf k J) ≅
      (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k I)) :=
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

/-- **The comparison of the twisted orientation sheaves over `V_I ∩ V_J`, on stalks**, for
`I ⊆ J`. Let `z` be a point of the preimage `φ_J⁻¹ U_J`, `j z` the same point of
`W_IJ = regZeroSetSlice h`, and `w : W_IJ → Z_J`, `ψ : W_IJ → Z_I` the inclusion and the footprint
map. Read through Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` for the inclusions
`φ_J⁻¹ U_J → Z_J` and `φ_I⁻¹ U_I → Z_I` and for `p = regZeroSetOverlapHom h`, the map of
`regZeroSetOverlapOrientationIso h` on the stalks at `z` is the map of
`regZeroSetSliceOrientationIso h` on the stalks at `j z`, read through `stalkPullbackIso` for `w`
and `ψ`, between the identifications of the stalks of `𝓕_J` at the equal points `z` and `w (j z)`
of `Z_J`, and of `𝓕_I` at the equal points `ψ (j z)` and `p z` of `Z_I`. -/
@[reassoc, elementwise]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_regZeroSetOverlapOrientationIso_hom
    {I J : Finset A} (h : I ⊆ J)
    (z : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
          Set (𝒜.regZeroSet J))))
        (𝒜.regZeroSetTwistedOrientationSheaf k J) z).hom ≫
      (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetOverlapOrientationIso k h).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (𝒜.regZeroSetOverlapHom h)
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k I)) z).inv ≫
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))
          (𝒜.regZeroSetTwistedOrientationSheaf k I) (𝒜.regZeroSetOverlapHom h z)).inv =
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J)))
          ((ConcreteCategory.congr_hom (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)
            z).symm.trans (TopCat.comp_app _ _ z))) ≫
        (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
          (𝒜.regZeroSetTwistedOrientationSheaf k J) (𝒜.regZeroSetOverlapInclusion h z)).hom ≫
        (Presheaf.stalkFunctor _ (𝒜.regZeroSetOverlapInclusion h z)).map
          (𝒜.regZeroSetSliceOrientationIso k h).hom.hom ≫
        (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint h))
          (𝒜.regZeroSetTwistedOrientationSheaf k I) (𝒜.regZeroSetOverlapInclusion h z)).inv ≫
        eqToHom (congrArg
          (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I)))
          ((TopCat.comp_app _ _ z).symm.trans (ConcreteCategory.congr_hom
            (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h) z))) := by
  have h3 := (Iso.eq_inv_comp _).2
    (Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app
      (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h)
      (𝒜.regZeroSetTwistedOrientationSheaf k I) z)
  rw [regZeroSetOverlapOrientationIso_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← Sheaf.stalkPullbackIso_hom_naturality_assoc, reassoc_of% h3]
  simp

/-- **The comparison of the chart orientation sheaves over `V_I ∩ V_J`, on the preimages**, for
`I ⊆ J`. Write `𝓕_I` for the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` with its `Γ_I`-action
(`regZeroSetOrientationEquivariantStructure`), `q_I : φ_I⁻¹ U_I → U_I` for the restriction of the
footprint map, and `f : U_J → U_I` for `(footprintInterIso I J).hom`. This is the isomorphism from
the sheaf on `U_I` of `Γ_I`-invariant sections of the pushforward along `q_I` of `𝓕_I`
restricted to `φ_I⁻¹ U_I`, to the pushforward along `f` of the sheaf on `U_J` of `Γ_J`-invariant
sections of the pushforward along `q_J` of `𝓕_J` restricted to `φ_J⁻¹ U_J`. These are the forms
that `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` gives to the
restrictions of `chartOrientationSheaf 𝒜 k I` and `chartOrientationSheaf 𝒜 k J`. It is the
composite (`chartOrientationSheafOverlapIso_def`) of

* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso` for the quotient
  map `p = regZeroSetOverlapHom h` by the kernel of the restriction `Γ_J → Γ_I`;
* the map of invariant pushforwards that the inverse of the `Γ_J`-equivariant isomorphism
  `regZeroSetOverlapOrientationIso h` induces;
* the inverse of `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIso`
  for `f`, along the square `q_J ≫ f = p ≫ q_I`
  (`regZeroSetOverlapHom_comp_ofHomRestrictPreimage`).

On sections it is described by `chartOrientationSheafOverlapIso_hom_app_apply`. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. -/
noncomputable def chartOrientationSheafOverlapIso {I J : Finset A} (h : I ⊆ J) :
    ((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
          (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))).invariantPushforward
        ((𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _) ≅
      (Sheaf.pushforward _ (𝒜.footprintInterIso I J).hom).obj
        (((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I))).invariantPushforward
          ((𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)))
          (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _)) :=
  EquivariantStructure.invariantPushforwardPullbackCompIso _ (Finset.restrict₂MonoidHom Γ h)
      (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
      (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
      (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
      (𝒜.surjective_regZeroSetOverlapHom h)
      (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h) ≪≫
    (EquivariantStructure.invariantPushforwardMapIso _ _ (𝒜.regZeroSetOverlapOrientationIso k h)
      (𝒜.isHom_regZeroSetOverlapOrientationIso_hom k h)).symm ≪≫
    (EquivariantStructure.invariantPushforwardPushforwardIso _ _ _
      (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h).symm).symm

theorem chartOrientationSheafOverlapIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.chartOrientationSheafOverlapIso k h =
      EquivariantStructure.invariantPushforwardPullbackCompIso _ (Finset.restrict₂MonoidHom Γ h)
          (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
          (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
          (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
          (𝒜.surjective_regZeroSetOverlapHom h)
          (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h) ≪≫
        (EquivariantStructure.invariantPushforwardMapIso _ _
          (𝒜.regZeroSetOverlapOrientationIso k h)
          (𝒜.isHom_regZeroSetOverlapOrientationIso_hom k h)).symm ≪≫
        (EquivariantStructure.invariantPushforwardPushforwardIso _ _ _
          (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h).symm).symm :=
  (rfl)

/-- **The sections of the comparison over `V_I ∩ V_J`, on the preimages.** Let `V` be open in
`U_I = footprintInter I J` and `s` a `Γ_I`-invariant section over `q_I⁻¹ V` of the restriction of
`𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` to `φ_I⁻¹ U_I`. Then `chartOrientationSheafOverlapIso h` maps it
to the `Γ_J`-invariant section over `q_J⁻¹ (f⁻¹ V)` of the restriction of `𝓕_J` to `φ_J⁻¹ U_J`
obtained by pulling `s` back along the footprint map `p = regZeroSetOverlapHom h` (the unit
`F ⟶ p_* p^* F`), restricting it along `p⁻¹ (q_I⁻¹ V) = q_J⁻¹ (f⁻¹ V)`, and applying the inverse
of `regZeroSetOverlapOrientationIso h`. -/
theorem chartOrientationSheafOverlapIso_hom_app_apply {I J : Finset A} (h : I ⊆ J)
    (V : Opens (𝒜.footprintInter I J))
    (s : (((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
          (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))).invariantPushforward
        ((𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I)
          _)).obj.obj (op V)) :
    (((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
          (𝒜.regZeroSetFootprint_restrictAction J)
          (𝒜.footprintInter J I))).invariantPushforwardObjEquiv
        ((𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)))
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _)
        ((Opens.map (𝒜.footprintInterIso I J).hom).obj V)
        ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso I J).hom
          (((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
            (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
              (𝒜.regZeroSetFootprint_restrictAction J)
              (𝒜.footprintInter J I))).invariantPushforward
            ((𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)))
            (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _))
          V).hom
          ((𝒜.chartOrientationSheafOverlapIso k h).hom.hom.app (op V) s)) :
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
            Set (𝒜.regZeroSet J))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k J)).obj.obj _) =
      (𝒜.regZeroSetOverlapOrientationIso k h).inv.hom.app _
        (((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).obj
            (𝒜.regZeroSetTwistedOrientationSheaf k I))).obj.map
          (eqToHom (congrArg op (show (Opens.map (𝒜.regZeroSetOverlapHom h)).obj
              ((Opens.map ((𝒜.footprintInter I J).ofHomRestrictPreimage
                (ofHom (𝒜.regZeroSetFootprint I)))).obj V) =
              (Opens.map ((𝒜.footprintInter J I).ofHomRestrictPreimage
                (ofHom (𝒜.regZeroSetFootprint J)))).obj
                ((Opens.map (𝒜.footprintInterIso I J).hom).obj V) by
            rw [← Opens.map_comp_obj, ← Opens.map_comp_obj,
              𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h])))
          ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapHom h)
            ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                Set (𝒜.regZeroSet I))))).obj
              (𝒜.regZeroSetTwistedOrientationSheaf k I))).app _
            (((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
              (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
                (𝒜.regZeroSetFootprint_restrictAction I)
                (𝒜.footprintInter I J))).invariantPushforwardObjEquiv
              ((𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
              (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
              V s).val)) := by
  rw [chartOrientationSheafOverlapIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  open EquivariantStructure in
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_inv_app_apply,
    invariantPushforwardMapIso_inv,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply]
  exact (ConcreteCategory.congr_hom
    ((𝒜.regZeroSetOverlapOrientationIso k h).inv.hom.naturality _) _).symm

/-- **The comparison of the chart orientation sheaves over `V_I ∩ V_J`**, for `I ⊆ J`. With
`U_I = footprintInter I J`, the open `V_I ∩ V_J` of the regular footprint `V_I`, and
`U_J = footprintInter J I`, the same set as an open of `V_J`, this is the isomorphism from the
restriction of `chartOrientationSheaf 𝒜 k I` to `U_I` to the pushforward, along the
homeomorphism `footprintInterIso I J : U_J ≅ U_I` that keeps each point of `X`, of the
restriction of `chartOrientationSheaf 𝒜 k J` to `U_J`. Both sheaves thus live on the one space
`U_I`. It is `chartOrientationSheafOverlapIso h` between the identifications
`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` of the
restrictions of the chart sheaves with invariant pushforwards from the preimages of `U_I` and
`U_J` (`chartOrientationSheafIso_def`). Neither local orientability nor the invertibility of the
orders of the groups `Γ_α` is assumed. -/
noncomputable def chartOrientationSheafIso {I J : Finset A} (h : I ⊆ J) :
    (𝒜.footprintInter I J).sheafRestrict.obj (𝒜.chartOrientationSheaf k I) ≅
      (Sheaf.pushforward _ (𝒜.footprintInterIso I J).hom).obj
        ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) :=
  (𝒜.footprintInter I J).sheafRestrict.mapIso (eqToIso (𝒜.chartOrientationSheaf_def k I)) ≪≫
    (𝒜.regZeroSetOrientationEquivariantStructure k I).sheafRestrictInvariantPushforwardIso _ _ _ ≪≫
    𝒜.chartOrientationSheafOverlapIso k h ≪≫
    (Sheaf.pushforward _ _).mapIso
      ((𝒜.regZeroSetOrientationEquivariantStructure k J).sheafRestrictInvariantPushforwardIso _ _
        _).symm ≪≫
    (Sheaf.pushforward _ _).mapIso ((𝒜.footprintInter J I).sheafRestrict.mapIso
      (eqToIso (𝒜.chartOrientationSheaf_def k J).symm))

theorem chartOrientationSheafIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.chartOrientationSheafIso k h =
      (𝒜.footprintInter I J).sheafRestrict.mapIso (eqToIso (𝒜.chartOrientationSheaf_def k I)) ≪≫
        (𝒜.regZeroSetOrientationEquivariantStructure k I).sheafRestrictInvariantPushforwardIso
          _ _ _ ≪≫
        𝒜.chartOrientationSheafOverlapIso k h ≪≫
        (Sheaf.pushforward _ _).mapIso
          ((𝒜.regZeroSetOrientationEquivariantStructure k J).sheafRestrictInvariantPushforwardIso
            _ _ _).symm ≪≫
        (Sheaf.pushforward _ _).mapIso ((𝒜.footprintInter J I).sheafRestrict.mapIso
          (eqToIso (𝒜.chartOrientationSheaf_def k J).symm)) :=
  (rfl)

/-- Two global sections `t_I` and `t_J` of `chartOrientationSheaf 𝒜 k I` and
`chartOrientationSheaf 𝒜 k J`, for `h : I ⊆ J`, are compatible when `chartOrientationSheafIso h`
sends the restriction of `t_I` to `U_I = footprintInter I J` to the restriction of `t_J` to
`U_J = footprintInter J I`, both read as sections over the top open of `U_I` through
`TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` and `TopCat.Sheaf.pushforward_obj_obj_obj`.
Such sections correspond under `chartOrientationSheafRestrictIso h` over every open of `X` inside
`V_I ∩ V_J` (`chartOrientationSheafRestrictIso_hom_hom_app_res_of_isCompatibleChartSection`). -/
def IsCompatibleChartSection {I J : Finset A} (h : I ⊆ J)
    (tI : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (tJ : ToType ((𝒜.chartOrientationSheaf k J).obj.obj (op ⊤))) : Prop :=
  (𝒜.chartOrientationSheafIso k h).hom.hom.app (op ⊤)
      (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k I) ⊤).symm
        ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI)) =
    eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
        ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) ⊤).symm
      (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k J) _).symm
        ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ))

theorem isCompatibleChartSection_def {I J : Finset A} (h : I ⊆ J)
    (tI : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (tJ : ToType ((𝒜.chartOrientationSheaf k J).obj.obj (op ⊤))) :
    𝒜.IsCompatibleChartSection k h tI tJ ↔
      (𝒜.chartOrientationSheafIso k h).hom.hom.app (op ⊤)
          (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
              (𝒜.chartOrientationSheaf k I) ⊤).symm
            ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI)) =
        eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
            ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) ⊤).symm
          (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
              (𝒜.chartOrientationSheaf k J) _).symm
            ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ)) :=
  Iff.rfl

/-- A family of global sections `t I` of the chart orientation sheaves
`chartOrientationSheaf 𝒜 k I`, over all finite `I`, is compatible when `t I` and `t J` are
compatible (`IsCompatibleChartSection`) for every `h : I ⊆ J`. The sections of the virtual
orientation sheaf over the footprints attached to such a family agree on overlaps
(`map_virtualOrientationSheafFootprintSection_inf_eq`). -/
def IsCompatibleChartSectionFamily
    (t : ∀ I : Finset A, ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤))) : Prop :=
  ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), 𝒜.IsCompatibleChartSection k h (t I) (t J)

theorem isCompatibleChartSectionFamily_def
    (t : ∀ I : Finset A, ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤))) :
    𝒜.IsCompatibleChartSectionFamily k t ↔
      ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), 𝒜.IsCompatibleChartSection k h (t I) (t J) :=
  Iff.rfl

/-- **The comparison of the chart orientation sheaves over `V_I ∩ V_J`, read on the preimages.**
Followed by the pushforward along `f = (footprintInterIso I J).hom` of the identification of the
restriction of `chartOrientationSheaf 𝒜 k J` to `U_J` with the `Γ_J`-invariant pushforward from
`φ_J⁻¹ U_J` (`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`),
`chartOrientationSheafIso h` is the same identification on the `I` side followed by
`chartOrientationSheafOverlapIso h`. -/
theorem chartOrientationSheafIso_hom_comp_pushforward_map {I J : Finset A} (h : I ⊆ J) :
    (𝒜.chartOrientationSheafIso k h).hom ≫
        (Sheaf.pushforward _ (𝒜.footprintInterIso I J).hom).map
          ((𝒜.footprintInter J I).sheafRestrict.map (eqToHom (𝒜.chartOrientationSheaf_def k J)) ≫
            ((𝒜.regZeroSetOrientationEquivariantStructure k J).sheafRestrictInvariantPushforwardIso
              (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.regZeroSetFootprint_restrictAction J)
              (𝒜.footprintInter J I)).hom) =
      ((𝒜.footprintInter I J).sheafRestrict.map (eqToHom (𝒜.chartOrientationSheaf_def k I)) ≫
          ((𝒜.regZeroSetOrientationEquivariantStructure k I).sheafRestrictInvariantPushforwardIso
            (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I)
            (𝒜.footprintInter I J)).hom) ≫
        (𝒜.chartOrientationSheafOverlapIso k h).hom := by
  rw [chartOrientationSheafIso_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom, Category.assoc,
    ← Functor.map_comp]
  rw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The sections of the comparison of the chart orientation sheaves over `V_I ∩ V_J`.** Let `V`
be open in `U_I = footprintInter I J`, `s` a section over `V` of the restriction of
`chartOrientationSheaf 𝒜 k I` to `U_I`, and `t` its image under `chartOrientationSheafIso h`, a
section over `f⁻¹ V` of the restriction of `chartOrientationSheaf 𝒜 k J` to `U_J`. Read `t` as a
`Γ_J`-invariant section over `q_J⁻¹ (f⁻¹ V)` of the restriction of
`𝓕_J = o_(X_J^reg) ⊗ o_(E_J)^∨` to `φ_J⁻¹ U_J`, through
`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`. It is obtained
from the `Γ_I`-invariant section `s̃` of `𝓕_I` over `φ_I⁻¹ V` that `s` is, by restricting `s̃` to
`φ_I⁻¹ U_I` (the unit of the inclusion, then the restriction to `q_I⁻¹ V`), pulling it back along
`p = regZeroSetOverlapHom h`, restricting it along `p⁻¹ (q_I⁻¹ V) = q_J⁻¹ (f⁻¹ V)`, and applying
the inverse of `regZeroSetOverlapOrientationIso h`. -/
theorem coe_invariantPushforwardObjEquiv_chartOrientationSheafIso_hom_app_apply {I J : Finset A}
    (h : I ⊆ J) (V : Opens (𝒜.footprintInter I J))
    (s : ((𝒜.footprintInter I J).sheafRestrict.obj (𝒜.chartOrientationSheaf k I)).obj.obj
      (op V)) :
    (((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
          (𝒜.regZeroSetFootprint_restrictAction J)
          (𝒜.footprintInter J I))).invariantPushforwardObjEquiv
        ((𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)))
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _)
        ((Opens.map (𝒜.footprintInterIso I J).hom).obj V)
        ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso I J).hom
          (((𝒜.regZeroSetOrientationEquivariantStructure k J).restrict _
            (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
              (𝒜.regZeroSetFootprint_restrictAction J)
              (𝒜.footprintInter J I))).invariantPushforward
            ((𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)))
            (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _))
          V).hom
          (((Sheaf.pushforward _ (𝒜.footprintInterIso I J).hom).map
            ((𝒜.footprintInter J I).sheafRestrict.map
                (eqToHom (𝒜.chartOrientationSheaf_def k J)) ≫
            ((𝒜.regZeroSetOrientationEquivariantStructure k J).sheafRestrictInvariantPushforwardIso
              (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.regZeroSetFootprint_restrictAction J)
              (𝒜.footprintInter J I)).hom)).hom.app (op V)
            ((𝒜.chartOrientationSheafIso k h).hom.hom.app (op V) s))) :
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
            Set (𝒜.regZeroSet J))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k J)).obj.obj _) =
      (𝒜.regZeroSetOverlapOrientationIso k h).inv.hom.app _
        (((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).obj
            (𝒜.regZeroSetTwistedOrientationSheaf k I))).obj.map
          (eqToHom (congrArg op (show (Opens.map (𝒜.regZeroSetOverlapHom h)).obj
              ((Opens.map ((𝒜.footprintInter I J).ofHomRestrictPreimage
                (ofHom (𝒜.regZeroSetFootprint I)))).obj V) =
              (Opens.map ((𝒜.footprintInter J I).ofHomRestrictPreimage
                (ofHom (𝒜.regZeroSetFootprint J)))).obj
                ((Opens.map (𝒜.footprintInterIso I J).hom).obj V) by
            rw [← Opens.map_comp_obj, ← Opens.map_comp_obj,
              𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h])))
          ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapHom h)
            ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                Set (𝒜.regZeroSet I))))).obj
              (𝒜.regZeroSetTwistedOrientationSheaf k I))).app _
            (((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
                ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                  Set (𝒜.regZeroSet I))))).obj
                (𝒜.regZeroSetTwistedOrientationSheaf k I)).presheaf.map
              (homOfLE (Opens.map_restrictPreimage_obj_le (ofHom (𝒜.regZeroSetFootprint I))
                (𝒜.footprintInter I J) V)).op
              ((Sheaf.pullbackPushforwardUnit _
                (𝒜.regZeroSetTwistedOrientationSheaf k I)).app
                (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
                  ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
                ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
                  (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) _
                  (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
                    ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforward
                      (ofHom (𝒜.regZeroSetFootprint I))
                      (𝒜.regZeroSetFootprint_restrictAction I)) V)
                    (((𝒜.footprintInter I J).sheafRestrict.map
                      (eqToHom (𝒜.chartOrientationSheaf_def k I))).hom.app (op V) s))))))) := by
  have := congrArg (fun φ ↦ φ.hom.app (op V) s)
    (𝒜.chartOrientationSheafIso_hom_comp_pushforward_map k h)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at this
  open EquivariantStructure in
  rw [this, chartOrientationSheafOverlapIso_hom_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply]

/-- **The comparison of the chart orientation sheaves over `V_I ∩ V_J`, on germs.** Let `V` be open
in `U_I = footprintInter I J`, `s` a section over `V` of the restriction of
`chartOrientationSheaf 𝒜 k I` to `U_I`, and `t` its image under `chartOrientationSheafIso h`, a
section over `f⁻¹ V` of the restriction of `chartOrientationSheaf 𝒜 k J` to `U_J`. Let `s̃` and
`t̃` be the `Γ_I`-invariant section of `𝓕_I` over `φ_I⁻¹ V` and the `Γ_J`-invariant section of
`𝓕_J` over `φ_J⁻¹ (f⁻¹ V)` that `s` and `t` are (through
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`). Let `z` be a point of
`W_IJ = regZeroSetSlice h` whose footprint lies in `V`, and `w : W_IJ → Z_J`, `ψ : W_IJ → Z_I` the
inclusion and the footprint map. Then the map on the stalks at `z` of
`regZeroSetSliceOrientationIso h : w^* 𝓕_J ≅ ψ^* 𝓕_I` sends the germ of `t̃` at `w z`, moved to
`w^* 𝓕_J` by Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`, to the germ of `s̃` at `ψ z`, moved to
`ψ^* 𝓕_I` by `stalkPullbackIso`. -/
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafIso
    {I J : Finset A} (h : I ⊆ J) (V : Opens (𝒜.footprintInter I J))
    (s : ((𝒜.footprintInter I J).sheafRestrict.obj (𝒜.chartOrientationSheaf k I)).obj.obj
      (op V))
    (z : TopCat.of (𝒜.regZeroSetSlice h))
    (hz : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj V))) :
    (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k h).hom.hom
      ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
        (𝒜.regZeroSetTwistedOrientationSheaf k J) z).hom
        (Presheaf.germ (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J))
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
            ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
              ((Opens.map (𝒜.footprintInterIso I J).hom).obj V)))
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) hz
          ((𝒜.regZeroSetOrientationEquivariantStructure k J).invariantPushforwardObjEquiv
            (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.regZeroSetFootprint_restrictAction J) _
            (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
              ((𝒜.regZeroSetOrientationEquivariantStructure k J).invariantPushforward
                (ofHom (𝒜.regZeroSetFootprint J))
                (𝒜.regZeroSetFootprint_restrictAction J))
              ((Opens.map (𝒜.footprintInterIso I J).hom).obj V))
              (((𝒜.footprintInter J I).sheafRestrict.map
                (eqToHom (𝒜.chartOrientationSheaf_def k J))).hom.app _
                ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso I J).hom
                  ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J))
                  V).hom ((𝒜.chartOrientationSheafIso k h).hom.hom.app (op V) s))))).val)) =
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint h))
        (𝒜.regZeroSetTwistedOrientationSheaf k I) z).hom
        (Presheaf.germ (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I))
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
            ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))
          (ofHom (𝒜.regZeroSetSliceFootprint h) z)
          (𝒜.ofHom_regZeroSetSliceFootprint_apply_mem h hz)
          ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv
            (ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) _
            (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
              ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforward
                (ofHom (𝒜.regZeroSetFootprint I))
                (𝒜.regZeroSetFootprint_restrictAction I)) V)
              (((𝒜.footprintInter I J).sheafRestrict.map
                (eqToHom (𝒜.chartOrientationSheaf_def k I))).hom.app (op V) s))).val) := by
  -- `z` is the image of the point `z'` of `φ_J⁻¹ U_J` with the same underlying point
  obtain ⟨z', rfl⟩ := 𝒜.surjective_regZeroSetOverlapInclusion h z
  obtain ⟨a, ha, hae⟩ := id hz
  have hq : (𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)) z' =
      a := by
    refine Subtype.ext ?_
    rw [Opens.coe_ofHomRestrictPreimage_apply]
    -- `change`: the inclusion of `W_IJ` into `Z_J` is `Subtype.val` by definition
    change _ = ofHom (𝒜.regZeroSetFootprint J)
      (𝒜.regZeroSetOverlapInclusion h z' : 𝒜.regZeroSet J) at hae
    rw [coe_regZeroSetOverlapInclusion_apply] at hae
    exact hae.symm
  have hzq : z' ∈ (Opens.map ((𝒜.footprintInter J I).ofHomRestrictPreimage
      (ofHom (𝒜.regZeroSetFootprint J)))).obj ((Opens.map (𝒜.footprintInterIso I J).hom).obj V) :=
    Opens.mem_map.2 (hq ▸ ha)
  -- the image of `s` under `chartOrientationSheafIso h`, read on `φ_J⁻¹ U_J`
  have hsec := 𝒜.coe_invariantPushforwardObjEquiv_chartOrientationSheafIso_hom_app_apply k h V s
  rw [← ConcreteCategory.comp_apply, Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at hsec
  open EquivariantStructure in
  rw [coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply] at hsec
  -- the stalk form of `regZeroSetOverlapOrientationIso h`, at the germ of `t̃`
  have key :=
    𝒜.stalkPullbackIso_hom_comp_stalkFunctor_map_regZeroSetOverlapOrientationIso_hom_apply k h z'
    (Presheaf.germ (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J))
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj V)))
      (ofHom (ContinuousMap.subtypeVal ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        (𝒜.footprintInter J I) : Set (𝒜.regZeroSet J))) z')
      (Opens.mem_map.1 (Opens.map_restrictPreimage_obj_le _ _ _ hzq))
      ((𝒜.regZeroSetOrientationEquivariantStructure k J).invariantPushforwardObjEquiv
        (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.regZeroSetFootprint_restrictAction J) _
        (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
          ((𝒜.regZeroSetOrientationEquivariantStructure k J).invariantPushforward
            (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J))
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj V))
          (((𝒜.footprintInter J I).sheafRestrict.map
            (eqToHom (𝒜.chartOrientationSheaf_def k J))).hom.app _
            ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso I J).hom
              ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J))
              V).hom ((𝒜.chartOrientationSheafIso k h).hom.hom.app (op V) s))))).val)
  -- `regZeroSetOverlapOrientationIso h` followed by its inverse, on sections
  have hΩ : ∀ U x, (𝒜.regZeroSetOverlapOrientationIso k h).hom.hom.app U
      ((𝒜.regZeroSetOverlapOrientationIso k h).inv.hom.app U x) = x := fun U x ↦
    ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetOverlapOrientationIso k h)).inv_hom_id_app_apply U x
  rw [Presheaf.germ_comp_eqToHom_stalk_apply
      (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J))
      ((ConcreteCategory.congr_hom (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h)
        z').symm.trans (TopCat.comp_app _ _ z')), Sheaf.germ_stalkPullbackIso_hom_apply,
    ← Presheaf.germ_res_apply _ (homOfLE (Opens.map_restrictPreimage_obj_le
      (ofHom (𝒜.regZeroSetFootprint J)) (𝒜.footprintInter J I) _)) z' hzq, hsec,
    Presheaf.stalkFunctor_map_germ_apply, hΩ, Presheaf.germ_res_apply',
    Sheaf.germ_stalkPullbackIso_inv_apply, Presheaf.germ_res_apply,
    Sheaf.germ_stalkPullbackIso_inv_apply] at key
  have e2 : ofHom (𝒜.regZeroSetSliceFootprint h) (𝒜.regZeroSetOverlapInclusion h z') =
      ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))) (𝒜.regZeroSetOverlapHom h z') :=
    (TopCat.comp_app _ _ z').symm.trans (ConcreteCategory.congr_hom
      (𝒜.regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint h) z')
  refine (Iso.inv_hom_id_apply (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint h))
    _ _) _).symm.trans ?_
  congr 1
  refine Eq.trans ?_ (Presheaf.germ_comp_eqToHom_stalk_apply _ e2.symm _
    (e2 ▸ 𝒜.ofHom_regZeroSetSliceFootprint_apply_mem h hz) _)
  rw [key]
  -- the two identifications of stalks at the equal points `ψ (j z')` and `p z'` cancel
  exact (eqToHom_symm_eqToHom_apply _ _).symm

/-! ### The comparison on an open of `X` inside `V_I ∩ V_J`

For a triple `I ⊆ J ⊆ K`, the comparisons of the three pairs live on the different spaces
`footprintInter I J`, `footprintInter J K` and `footprintInter I K`. To compare them, each chart
sheaf `chartOrientationSheaf 𝒜 k I` is pushed forward once along the inclusion `ι_I : V_I → X`,
and `chartOrientationSheafIso h` is evaluated on the opens of `V_I ∩ V_J` that come from an open
`U` of `X` inside both footprints. The result compares the restrictions to `U` of the sheaves
`ι_I_* 𝓛_I` and `ι_J_* 𝓛_J` on `X`, so that the comparisons of all three pairs over
`U ⊆ V_I ∩ V_J ∩ V_K` are isomorphisms between sheaves on the one space `U`. -/

/-- Let `W` be an open of `X` inside `V_J`. Its preimage under the inclusion `V_I → X` lies in
`U_I = footprintInter I J`. -/
theorem map_subtypeVal_obj_le_footprintInter {I J : Finset A} {W : Opens (TopCat.of X)}
    (hW : (W : Set X) ⊆ 𝒜.footprint J) :
    (Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W ≤
      𝒜.footprintInter I J :=
  fun _ hx ↦ 𝒜.mem_footprintInter.2 (hW hx)

/-- Let `W` be an open of `X` inside `V_J`. Its preimage under the inclusion `V_I → X` lies in
`U_I = footprintInter I J`, so it is the image in `V_I` of its own preimage in `U_I`. -/
theorem functor_obj_map_obj_footprintInter {I J : Finset A} {W : Opens (TopCat.of X)}
    (hW : (W : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
      ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W)) =
      (Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W :=
  (Opens.functor_map_eq_inf _ _).trans <| inf_eq_left.2 <|
    𝒜.map_subtypeVal_obj_le_footprintInter hW

/-- Let `W` be an open of `X` inside `V_I`. Take the open of `U_I = footprintInter I J` over `W`,
its preimage under the homeomorphism `footprintInterIso I J : U_J ≅ U_I`, and the image of that in
`V_J`: the result is the preimage of `W` under the inclusion `V_J → X`. -/
theorem functor_obj_map_obj_footprintInterIso {I J : Finset A} {W : Opens (TopCat.of X)}
    (hW : (W : Set X) ⊆ 𝒜.footprint I) :
    (𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
      ((Opens.map (𝒜.footprintInterIso I J).hom).obj
        ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W))) =
      (Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj W := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, ?_⟩, ?_, rfl⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : (((𝒜.footprintInterIso I J).hom y : 𝒜.footprint I) : X) ∈ W := hy
    rwa [𝒜.coe_footprintInterIso_hom_apply] at hy'
  · exact 𝒜.map_subtypeVal_obj_le_footprintInter hW hx
  · -- membership in a preimage is membership of the image, by definition
    change (((𝒜.footprintInterIso I J).hom ⟨x, _⟩ : 𝒜.footprint I) : X) ∈ W
    rwa [𝒜.coe_footprintInterIso_hom_apply]

/-- The component of `chartOrientationSheafIso h` on an open `W` of `U_I`, with the sections of
the chart sheaves over the images of `W` and of `f⁻¹ W` as source and target, so that it composes
with restriction maps of the chart sheaves under `rw`. -/
private noncomputable def chartOrientationSheafIsoAppIso {I J : Finset A} (h : I ⊆ J)
    (W : Opens (TopCat.of (𝒜.footprintInter I J))) :
    (𝒜.chartOrientationSheaf k I).obj.obj
        (op ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj W)) ≅
      (𝒜.chartOrientationSheaf k J).obj.obj
        (op ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj W))) :=
  ((sheafToPresheaf _ _).mapIso (𝒜.chartOrientationSheafIso k h)).app (op W)

/-- The comparison of the chart orientation sheaves over an open `W ⊆ V_I ∩ V_J` of `X`: the
component of `chartOrientationSheafIso h` on the open of `U_I = footprintInter I J` over `W`,
between the restriction maps along the equalities of opens `functor_obj_map_obj_footprintInter`
and `functor_obj_map_obj_footprintInterIso`, as an isomorphism from the sections of
`chartOrientationSheaf 𝒜 k I` over `ι_I⁻¹ W` to those of `chartOrientationSheaf 𝒜 k J` over
`ι_J⁻¹ W`. The components of `chartOrientationSheafRestrictIso` are these, at the images in `X` of
the opens of `U`. -/
noncomputable def chartOrientationSheafOpensIso {I J : Finset A} (h : I ⊆ J)
    (W : Opens (TopCat.of X)) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.chartOrientationSheaf k I).obj.obj
        (op ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W)) ≅
      (𝒜.chartOrientationSheaf k J).obj.obj
        (op ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj W)) :=
  (𝒜.chartOrientationSheaf k I).obj.mapIso
      (eqToIso (𝒜.functor_obj_map_obj_footprintInter hWJ)).op ≪≫
    𝒜.chartOrientationSheafIsoAppIso k h _ ≪≫
    (𝒜.chartOrientationSheaf k J).obj.mapIso
      (eqToIso (𝒜.functor_obj_map_obj_footprintInterIso hWI)).op.symm

/-- The comparison `chartOrientationSheafOpensIso h W hWI hWJ` is the component of
`chartOrientationSheafIso h` at the open of `U_I = footprintInter I J` over `W`, after the
restriction map of `chartOrientationSheaf 𝒜 k I` along `functor_obj_map_obj_footprintInter` and
before that of `chartOrientationSheaf 𝒜 k J` along `functor_obj_map_obj_footprintInterIso`. The
other maps are the identities `eqToHom` of `TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` and
`TopCat.Sheaf.pushforward_obj_obj_obj`, which describe the sections of a restriction and of a
pushforward. -/
theorem chartOrientationSheafOpensIso_hom {I J : Finset A} (h : I ⊆ J)
    (W : Opens (TopCat.of X)) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.chartOrientationSheafOpensIso k h W hWI hWJ).hom =
      (𝒜.chartOrientationSheaf k I).obj.map
          (eqToHom (𝒜.functor_obj_map_obj_footprintInter hWJ)).op ≫
        eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj' _ _).symm ≫
        (𝒜.chartOrientationSheafIso k h).hom.hom.app
          (op ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W))) ≫
        eqToHom (Sheaf.pushforward_obj_obj_obj _ _ _) ≫
        eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj' _ _) ≫
        (𝒜.chartOrientationSheaf k J).obj.map
          (eqToHom (𝒜.functor_obj_map_obj_footprintInterIso hWI).symm).op :=
  (rfl)

/-- **Naturality of the comparison in the open.** For opens `W' ≤ W` of `X` with
`W ⊆ V_I ∩ V_J`, restricting a section of `chartOrientationSheaf 𝒜 k I` from `ι_I⁻¹ W` to
`ι_I⁻¹ W'` and then applying `chartOrientationSheafOpensIso h W'` is the same as applying
`chartOrientationSheafOpensIso h W` and then restricting from `ι_J⁻¹ W` to `ι_J⁻¹ W'`. -/
theorem chartOrientationSheafOpensIso_hom_naturality {I J : Finset A} (h : I ⊆ J)
    {W' W : Opens (TopCat.of X)} (hW : W' ≤ W) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.chartOrientationSheaf k I).obj.map
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
            (homOfLE hW)).op ≫
        (𝒜.chartOrientationSheafOpensIso k h W' ((show (W' : Set X) ⊆ W from hW).trans hWI)
          ((show (W' : Set X) ⊆ W from hW).trans hWJ)).hom =
      (𝒜.chartOrientationSheafOpensIso k h W hWI hWJ).hom ≫
        (𝒜.chartOrientationSheaf k J).obj.map
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).map
            (homOfLE hW)).op := by
  have hn : (𝒜.chartOrientationSheaf k I).obj.map
        ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.map
          ((Opens.map (𝒜.footprintInter I J).ofHomVal).map
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
              (homOfLE hW)))).op ≫
      (𝒜.chartOrientationSheafIsoAppIso k h _).hom =
      (𝒜.chartOrientationSheafIsoAppIso k h _).hom ≫
      (𝒜.chartOrientationSheaf k J).obj.map
        ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.map
          ((Opens.map (𝒜.footprintInterIso I J).hom).map
            ((Opens.map (𝒜.footprintInter I J).ofHomVal).map
              ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
                (homOfLE hW))))).op :=
    (𝒜.chartOrientationSheafIso k h).hom.hom.naturality _
  simp only [chartOrientationSheafOpensIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, Category.assoc, Category.assoc, ← Functor.map_comp]
  calc _ = (𝒜.chartOrientationSheaf k I).obj.map
          (eqToIso (𝒜.functor_obj_map_obj_footprintInter hWJ)).op.hom ≫
        (𝒜.chartOrientationSheaf k I).obj.map
          ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.map
            ((Opens.map (𝒜.footprintInter I J).ofHomVal).map
              ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).map
                (homOfLE hW)))).op ≫
        (𝒜.chartOrientationSheafIsoAppIso k h _).hom ≫
        (𝒜.chartOrientationSheaf k J).obj.map
          (eqToIso (𝒜.functor_obj_map_obj_footprintInterIso
            ((show (W' : Set X) ⊆ W from hW).trans hWI))).op.symm.hom := by
        rw [← Functor.map_comp_assoc]
        congr 2
    _ = _ := by
        slice_lhs 2 3 => rw [hn]
        rw [Category.assoc, ← Functor.map_comp]
        congr 3

/-- **The comparison of the chart orientation sheaves on an open `U ⊆ V_I ∩ V_J` of `X`**, for
`I ⊆ J`. With `ι_I : V_I → X` the inclusion of the regular footprint, this is the isomorphism
from the restriction to `U` of the pushforward `ι_I_* (chartOrientationSheaf 𝒜 k I)` to the
restriction to `U` of `ι_J_* (chartOrientationSheaf 𝒜 k J)`. On an open `D` of `U`, it is the
component of `chartOrientationSheafIso h` on the open of `U_I = footprintInter I J` over the image
of `D`, between the restriction maps along the equalities of opens
`functor_obj_map_obj_footprintInter` and `functor_obj_map_obj_footprintInterIso`
(`chartOrientationSheafRestrictIso_hom_hom_app`).

For `I ⊆ J ⊆ K` and `U` inside `V_I ∩ V_J ∩ V_K`, the isomorphisms of the pairs `I ⊆ J`,
`J ⊆ K` and `I ⊆ K` on `U` are between the restrictions to `U` of the three sheaves
`ι_I_* 𝓛_I`, `ι_J_* 𝓛_J` and `ι_K_* 𝓛_K`, so that they can be composed and compared. -/
noncomputable def chartOrientationSheafRestrictIso {I J : Finset A} (h : I ⊆ J)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I)) ≅
      U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint J)))).obj (𝒜.chartOrientationSheaf k J)) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun D ↦ 𝒜.chartOrientationSheafOpensIso k h _
      ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D.unop).trans hUI)
      ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D.unop).trans hUJ))
    (by
      intro D D' i
      have key := 𝒜.chartOrientationSheafOpensIso_hom_naturality k h
        (leOfHom (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.map i.unop))
        ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D.unop).trans hUI)
        ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D.unop).trans hUJ)
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      rw [← i.op_unop, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        U.sheafRestrict_obj_pushforward_obj_obj_map_apply _ _ _ s,
        U.sheafRestrict_obj_pushforward_obj_obj_map_apply]
      -- `key` is stated between the sections of the chart sheaves, which are those of the
      -- restrictions to `U` of the pushforwards
      exact (ConcreteCategory.comp_apply _ _ s).symm.trans
        ((ConcreteCategory.congr_hom key s).trans (ConcreteCategory.comp_apply _ _ s)))

/-- **The comparison on an open `U ⊆ V_I ∩ V_J` of `X`, on an open `D` of `U`.** The component of
`chartOrientationSheafRestrictIso h U hUI hUJ` at `D` is the component of
`chartOrientationSheafIso h` at the open `W` of `U_I = footprintInter I J` over the image of `D`
in `X`, after the restriction map of `chartOrientationSheaf 𝒜 k I` along the equality
`functor_obj_map_obj_footprintInter` of the image of `W` in `V_I` with the preimage of `D`, and
before the restriction map of `chartOrientationSheaf 𝒜 k J` along the equality
`functor_obj_map_obj_footprintInterIso`. The other maps are the identities `eqToHom` of
`TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` and `TopCat.Sheaf.pushforward_obj_obj_obj`,
which describe the sections of a restriction and of a pushforward. -/
theorem chartOrientationSheafRestrictIso_hom_hom_app {I J : Finset A} (h : I ⊆ J)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (D : Opens U) :
    (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D) =
      eqToHom (U.sheafRestrict_obj_obj_obj' _ D) ≫
        eqToHom (Sheaf.pushforward_obj_obj_obj _ _ _) ≫
        (𝒜.chartOrientationSheaf k I).obj.map
          (eqToHom (𝒜.functor_obj_map_obj_footprintInter
            ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUJ))).op ≫
        eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj' _ _).symm ≫
        (𝒜.chartOrientationSheafIso k h).hom.hom.app
          (op ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
            ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
              (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))) ≫
        eqToHom (Sheaf.pushforward_obj_obj_obj _ _ _) ≫
        eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj' _ _) ≫
        (𝒜.chartOrientationSheaf k J).obj.map
          (eqToHom (𝒜.functor_obj_map_obj_footprintInterIso
            ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUI)).symm).op ≫
        eqToHom (Sheaf.pushforward_obj_obj_obj _ _ _).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ D).symm :=
  (rfl)

/-- The component of `chartOrientationSheafRestrictIso h U hUI hUJ` at an open `D` of `U` is the
comparison `chartOrientationSheafOpensIso h` over any open `W` of `X` equal to the image of `D`. -/
theorem chartOrientationSheafRestrictIso_hom_hom_app_eq_opensIso {I J : Finset A}
    (h : I ⊆ J) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (D : Opens U) {W : Opens (TopCat.of X)}
    (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J)
    (hD : U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D = W) :
    (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D) =
      eqToHom (by rw [Opens.sheafRestrict_obj_obj_obj', Sheaf.pushforward_obj_obj_obj, hD]) ≫
        (𝒜.chartOrientationSheafOpensIso k h W hWI hWJ).hom ≫
        eqToHom (by rw [Opens.sheafRestrict_obj_obj_obj', Sheaf.pushforward_obj_obj_obj, hD]) := by
  subst hD
  -- the components of `chartOrientationSheafRestrictIso` are built from
  -- `chartOrientationSheafOpensIso`, and the two `eqToHom`s are identities
  exact (Category.id_comp _).symm.trans (Category.comp_id _).symm

/-- **The comparison on an open of `X` depends only on that open.** Let `U` and `V` be opens of
`X` inside `V_I ∩ V_J`, and `D`, `D'` opens of `U` and `V` with the same image in `X`. The
components of `chartOrientationSheafRestrictIso h` at `D`, on `U`, and at `D'`, on `V`, agree up to
the identifications of the sections of the restrictions to `U` and to `V` over `D` and `D'` with
the sections over their common image. -/
theorem chartOrientationSheafRestrictIso_hom_hom_app_eq_of_functor_obj_eq {I J : Finset A}
    (h : I ⊆ J) {U V : Opens (TopCat.of X)} (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (hVI : (V : Set X) ⊆ 𝒜.footprint I)
    (hVJ : (V : Set X) ⊆ 𝒜.footprint J) {D : Opens U} {D' : Opens V}
    (hD : U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D =
      V.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D') :
    (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D) =
      eqToHom (by rw [Opens.sheafRestrict_obj_obj_obj', Opens.sheafRestrict_obj_obj_obj', hD]) ≫
        (𝒜.chartOrientationSheafRestrictIso k h V hVI hVJ).hom.hom.app (op D') ≫
        eqToHom (by
          rw [Opens.sheafRestrict_obj_obj_obj', Opens.sheafRestrict_obj_obj_obj', hD]) := by
  have hI := (V.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D').trans hVI
  have hJ := (V.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D').trans hVJ
  rw [𝒜.chartOrientationSheafRestrictIso_hom_hom_app_eq_opensIso k h U hUI hUJ D hI hJ hD,
    𝒜.chartOrientationSheafRestrictIso_hom_hom_app_eq_opensIso k h V hVI hVJ D' hI hJ rfl]
  simp

/-- **The comparison on an open `U ⊆ V_I ∩ V_J` of `X`, on germs.** Let `D` be open in `U`, `D'`
its image in `X`, `s` a section over `D` of the restriction to `U` of `ι_I_* 𝓛_I`, and `t` its
image under `chartOrientationSheafRestrictIso h`, a section of the restriction of `ι_J_* 𝓛_J`.
Let `s̃` and `t̃` be the `Γ_I`-invariant section of `𝓕_I` over `φ_I⁻¹ (ι_I⁻¹ D')` and the
`Γ_J`-invariant section of `𝓕_J` over `φ_J⁻¹ (ι_J⁻¹ D')` that `s` and `t` are (through
`chartOrientationSheafObjEquiv`). For a point `z` of `W_IJ = regZeroSetSlice h` whose footprint
lies in `D'`, the map on the stalks at `z` of
`regZeroSetSliceOrientationIso h : w^* 𝓕_J ≅ ψ^* 𝓕_I` sends the germ of `t̃` at `w z` to the germ
of `s̃` at `ψ z`, both moved by Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`. This is
`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafIso` with the opens
of `U_I` and `U_J` replaced by preimages of the one open `D'` of `X`. -/
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso
    {I J : Finset A} (h : I ⊆ J) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (D : Opens U)
    (s : (U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I))).obj.obj (op D))
    (z : TopCat.of (𝒜.regZeroSetSlice h))
    (hz : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))) :
    (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k h).hom.hom
      ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))
        (𝒜.regZeroSetTwistedOrientationSheaf k J) z).hom
        (Presheaf.germ (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J))
          _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z) hz
          (𝒜.chartOrientationSheafObjEquiv k J _
            (eqToHom (Sheaf.pushforward_obj_obj_obj
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))
              (𝒜.chartOrientationSheaf k J) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))
            (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
                (𝒜.chartOrientationSheaf k J)) D)
              ((𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D)
                s)))).val)) =
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint h))
        (𝒜.regZeroSetTwistedOrientationSheaf k I) z).hom
        (Presheaf.germ (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I))
          _ (ofHom (𝒜.regZeroSetSliceFootprint h) z)
          (𝒜.ofHom_regZeroSetSliceFootprint_apply_mem_map_map h hz)
          (𝒜.chartOrientationSheafObjEquiv k I _
            (eqToHom (Sheaf.pushforward_obj_obj_obj
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
              (𝒜.chartOrientationSheaf k I) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))
            (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
                (𝒜.chartOrientationSheaf k I)) D) s))).val) := by
  rw [chartOrientationSheafObjEquiv_apply, chartOrientationSheafObjEquiv_apply]
  have hz₀ : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj
            ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
              ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
                (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D))))) := by
    rw [𝒜.functor_obj_map_obj_footprintInterIso
    ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUI)]
    exact hz
  have key := 𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafIso k h
    _ ((eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I)) D) ≫
      eqToHom (Sheaf.pushforward_obj_obj_obj (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
        (𝒜.chartOrientationSheaf k I) (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)) ≫
      (𝒜.chartOrientationSheaf k I).obj.map
        (eqToHom (𝒜.functor_obj_map_obj_footprintInter
            ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUJ))).op ≫
      eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj' (𝒜.chartOrientationSheaf k I)
        ((Opens.map (𝒜.footprintInter I J).ofHomVal).obj
          ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))).symm) s) z hz₀
  rw [← Presheaf.germ_res_apply' _ ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).op.map
      (eqToHom (𝒜.functor_obj_map_obj_footprintInterIso
            ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUI)).symm).op) _ hz,
    ← EquivariantStructure.coe_invariantPushforwardObjEquiv_map_apply] at key
  rw [← Presheaf.germ_res_apply' _ ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).op.map
      (eqToHom (𝒜.functor_obj_map_obj_footprintInter
            ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUJ))).op) _
      (𝒜.ofHom_regZeroSetSliceFootprint_apply_mem h hz₀),
    ← EquivariantStructure.coe_invariantPushforwardObjEquiv_map_apply]
  convert key using 5
  · rw [chartOrientationSheafRestrictIso_hom_hom_app]
    simp only [ConcreteCategory.comp_apply, ObjectProperty.eqToHom_hom, eqToHom_app, eqToHom_map,
      Sheaf.pushforwardObjObjIso_hom_def]
    congr 1
    apply eq_of_heq
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    refine Functor.map_apply_heq_of_eq (congrArg (·.obj) (𝒜.chartOrientationSheaf_def k J)) _ ?_
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    refine HEq.symm ?_
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    exact heq_of_eq (ConcreteCategory.id_apply _)
  · simp only [ConcreteCategory.comp_apply, ObjectProperty.eqToHom_hom, eqToHom_app, eqToHom_map]
    apply eq_of_heq
    refine HEq.symm ?_
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    refine Functor.map_apply_heq_of_eq (congrArg (·.obj) (𝒜.chartOrientationSheaf_def k I)) _ ?_
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    refine HEq.symm ?_
    repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
    rfl

/-- **Compatible global sections correspond under the comparison on an open `W ⊆ V_I ∩ V_J`.**
Let `t_I` and `t_J` be global sections of `chartOrientationSheaf 𝒜 k I` and
`chartOrientationSheaf 𝒜 k J` that are compatible (`IsCompatibleChartSection h`). Then for every
open `W` of `X` inside `V_I ∩ V_J`, the comparison `chartOrientationSheafOpensIso h W hWI hWJ`
sends the restriction of `t_I` to the preimage of `W` in `V_I` to the restriction of `t_J` to the
preimage of `W` in `V_J`. -/
theorem chartOrientationSheafOpensIso_hom_res_of_isCompatibleChartSection
    {I J : Finset A} (h : I ⊆ J)
    (tI : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (tJ : ToType ((𝒜.chartOrientationSheaf k J).obj.obj (op ⊤)))
    (ht : 𝒜.IsCompatibleChartSection k h tI tJ)
    (W : Opens (TopCat.of X)) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.chartOrientationSheafOpensIso k h W hWI hWJ).hom
        ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI) =
      (𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ := by
  -- the open of `U_I` above `W`
  set V : Opens (𝒜.footprintInter I J) := (Opens.map (𝒜.footprintInter I J).ofHomVal).obj
    ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W)
  have hn := ConcreteCategory.congr_hom
    ((𝒜.chartOrientationSheafIso k h).hom.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op)
    (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k I) ⊤).symm
          ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI))
  rw [isCompatibleChartSection_def] at ht
  simp only [ConcreteCategory.comp_apply, ht] at hn
  have eI : ((𝒜.footprintInter I J).sheafRestrict.obj (𝒜.chartOrientationSheaf k I)).obj.map
        (homOfLE (le_top : V ≤ ⊤)).op
        (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k I) ⊤).symm
          ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI)) =
      eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj' (𝒜.chartOrientationSheaf k I)
          V).symm ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI) := by
    refine (eqToHom_symm_eqToHom_apply ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
      (𝒜.chartOrientationSheaf k I) V) _).symm.trans ?_
    congr 1
    rw [Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_obj_obj_map_apply,
      eqToHom_eqToHom_apply, eqToHom_apply_self, Functor.map_map_apply]
  have eJ : ((Sheaf.pushforward _ (𝒜.footprintInterIso I J).hom).obj
        ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J))).obj.map
        (homOfLE (le_top : V ≤ ⊤)).op
        (eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
          ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) ⊤).symm
          (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k J) _).symm
          ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ))) =
      eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
          ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) V).symm
        (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k J) _).symm
          ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ)) := by
    rw [Sheaf.pushforward_obj_obj_map_eqToHom_pushforward_obj_obj_obj_symm_apply]
    congr 1
    refine (eqToHom_symm_eqToHom_apply ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
      (𝒜.chartOrientationSheaf k J) _) _).symm.trans ?_
    congr 1
    rw [Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_obj_obj_map_apply,
      eqToHom_eqToHom_apply, eqToHom_apply_self, Functor.map_map_apply]
  rw [eI, eJ] at hn
  rw [chartOrientationSheafOpensIso_hom]
  simp only [ConcreteCategory.comp_apply, eqToHom_eqToHom_apply]
  rw [Functor.map_map_apply, hn]
  simp only [eqToHom_eqToHom_apply, eqToHom_apply_self]
  rw [Functor.map_map_apply]

/-- **Compatible global sections correspond under the comparison on an open `U ⊆ V_I ∩ V_J`.**
Let `t_I` and `t_J` be global sections of `chartOrientationSheaf 𝒜 k I` and
`chartOrientationSheaf 𝒜 k J` that are compatible (`IsCompatibleChartSection h`): the isomorphism
`chartOrientationSheafIso h` sends the restriction of `t_I` to `U_I = footprintInter I J` to the
restriction of `t_J` to `U_J = footprintInter J I`. Then for every open `U` of `X` inside
`V_I ∩ V_J` and every open `D` of `U`, the component of
`chartOrientationSheafRestrictIso h U hUI hUJ` at `D` sends the section of the restriction to `U`
of `ι_I_* 𝓛_I` given by the restriction of `t_I` to the preimage of `D` in `V_I` to the section of
the restriction of `ι_J_* 𝓛_J` given by the restriction of `t_J` to the preimage of `D` in
`V_J`. -/
theorem chartOrientationSheafRestrictIso_hom_hom_app_res_of_isCompatibleChartSection
    {I J : Finset A} (h : I ⊆ J)
    (tI : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (tJ : ToType ((𝒜.chartOrientationSheaf k J).obj.obj (op ⊤)))
    (ht : 𝒜.IsCompatibleChartSection k h tI tJ)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (D : Opens U) :
    (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom.hom.app (op D)
        (eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
            (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
              (𝒜.chartOrientationSheaf k I)) D).symm
          (eqToHom (Sheaf.pushforward_obj_obj_obj
              (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.chartOrientationSheaf k I)
              (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)).symm
            ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI))) =
      eqToHom (U.sheafRestrict_obj_obj_obj' ((Sheaf.pushforward _
            (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
              (𝒜.chartOrientationSheaf k J)) D).symm
        (eqToHom (Sheaf.pushforward_obj_obj_obj
            (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J))) (𝒜.chartOrientationSheaf k J)
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)).symm
          ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op tJ)) := by
  rw [𝒜.chartOrientationSheafRestrictIso_hom_hom_app_eq_opensIso k h U hUI hUJ D
    ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUI)
    ((U.coe_isOpenEmbedding_ofHomVal_functor_obj_subset D).trans hUJ) rfl]
  simp only [ConcreteCategory.comp_apply, eqToHom_eqToHom_apply, eqToHom_apply_self]
  rw [𝒜.chartOrientationSheafOpensIso_hom_res_of_isCompatibleChartSection k h tI tJ ht]

end TauCeti.ImplicitAtlasWithBoundary

end
