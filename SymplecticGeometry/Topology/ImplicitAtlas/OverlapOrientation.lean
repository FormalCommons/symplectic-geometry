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
  (`chartOrientationSheafIso_def`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 (the implicit atlas, its charts and the slices) and Definition A.6.2 (the
  orientation sheaf).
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
    ConcreteCategory.hom_ofHom, ContinuousMap.subtypeVal_apply, coe_regZeroSetOverlapHom_apply]
  refine congrArg _ (congrArg _ (congrArg _ (Subtype.ext ?_)))
  rw [coe_regZeroSetOverlapInclusion_apply, Set.coe_inclusion]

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
      restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
        (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
          (𝒜.mapsTo_regLocusAct_regZeroSet J))
        (𝒜.regZeroSetSlice h) (𝒜.mapsTo_restrictAction_regZeroSetSlice h) g
        (𝒜.regZeroSetOverlapInclusion h x) := by
  refine Subtype.ext ?_
  rw [restrictAction_apply_coe,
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
* the identification of the pushforwards along `p ≫ q_I = q_J ≫ f`
  (`regZeroSetOverlapHom_comp_ofHomRestrictPreimage`);
* the map of invariant pushforwards that the inverse of the `Γ_J`-equivariant isomorphism
  `regZeroSetOverlapOrientationIso h` induces;
* the inverse of `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIso`
  for `f`.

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
    EquivariantStructure.invariantPushforwardIsoOfEq _ _
      -- `by`: the type of `y` is known only once the source of the composite is elaborated
      (fun g y ↦ by
        exact congrArg (𝒜.footprintInterIso I J).hom
          (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _ g y))
      (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h) ≪≫
    (EquivariantStructure.invariantPushforwardMapIso _ _ (𝒜.regZeroSetOverlapOrientationIso k h)
      (𝒜.isHom_regZeroSetOverlapOrientationIso_hom k h)).symm ≪≫
    (EquivariantStructure.invariantPushforwardPushforwardIso _ _ _ _ rfl).symm

theorem chartOrientationSheafOverlapIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.chartOrientationSheafOverlapIso k h =
      EquivariantStructure.invariantPushforwardPullbackCompIso _ (Finset.restrict₂MonoidHom Γ h)
          (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
          (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
          (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
          (𝒜.surjective_regZeroSetOverlapHom h)
          (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h) ≪≫
        EquivariantStructure.invariantPushforwardIsoOfEq _ _
          (fun g y ↦ by
            exact congrArg (𝒜.footprintInterIso I J).hom
              (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction J) _
                g y))
          (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h) ≪≫
        (EquivariantStructure.invariantPushforwardMapIso _ _
          (𝒜.regZeroSetOverlapOrientationIso k h)
          (𝒜.isHom_regZeroSetOverlapOrientationIso_hom k h)).symm ≪≫
        (EquivariantStructure.invariantPushforwardPushforwardIso _ _ _ _ rfl).symm :=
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
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k J))).obj.obj _) =
      (𝒜.regZeroSetOverlapOrientationIso k h).inv.hom.app _
        (((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).obj
            ((sheafCompose _ (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
              (𝒜.regZeroSetOrientationSheaf k I)))).obj.map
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
              ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
                (𝒜.regZeroSetOrientationSheaf k I)))).app _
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
    coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfEq_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply]
  -- `erw`: the remaining restriction is along the equality of `(Opens.map (q_J ≫ f)).obj V`
  -- with `(Opens.map q_J).obj ((Opens.map f).obj V)`, which holds only by unfolding `Opens.map`
  erw [eqToHom_refl, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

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

end TauCeti.ImplicitAtlasWithBoundary

end
