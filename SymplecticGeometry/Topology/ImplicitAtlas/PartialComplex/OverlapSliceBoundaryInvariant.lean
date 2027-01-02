/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceBoundarySquare
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Quotient

/-!
# The boundary square over `V_I ∩ V_J` on invariant sections, up to the quotient by `Γ_(J∖I)`

Let `𝒜` be an implicit atlas with boundary, `𝒜' = 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`
its boundary atlas and `I ⊆ J`. Keep the notation of
`PartialComplex/OverlapSliceBoundarySquare.lean`: `L ⊆ Z_J` and `P ⊆ Z_I` are the zeros whose
footprint lies in `V_I ∩ V_J`, `p : L → P` the footprint map, `ι_L : L' → L` and `ι_P : P' → P`
the inclusions of the same spaces of `𝒜'`, `𝓞_IJ` the twisted orientation sheaf of the slice on
`L` and `𝓕_I` the sheaf `o_(X_I^reg) ⊗ o(E_I)^∨` on `Z_I`. Write `U_I = footprintInter I J`, an
open of `V_I`, `q : P → U_I` for the footprint map and `U'_I`, `q'` for those of `𝒜'`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.footprintInterBoundaryInclusion I J`: the inclusion
  `j : U'_I → U_I`, the restriction of `footprintBoundaryInclusion I : ∂V_I → V_I`, with the
  squares `q' ≫ j = ι_P ≫ q`
  (`ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion`) and
  `(p' ≫ q') ≫ j = ι_L ≫ (p ≫ q)`
  (`regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion`).
* `invariantPushforwardPullbackCompIso_inv_comp_regZeroSetOrientationSheafBoundaryMap`: the
  square of sheaves on `U_I`. Its horizontal maps are the map of `Γ_J`-invariant pushforwards
  along `p ≫ q` induced by `regZeroSetOverlapSliceOrientationIso k h`, followed by the inverse of
  the passage to the quotient by the kernel of `Γ_J → Γ_I`
  (`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`), for `𝒜` and
  (pushed forward along `j`) for `𝒜'`: the first two middle factors of
  `regZeroSetOverlapSliceVirtualOrientationIso`. Its left side is the map of invariant
  pushforwards induced by the boundary map `regZeroSetOverlapSliceOrientationSheafBoundaryMap`
  of the slice, its right side the one induced by the restriction of the raw boundary map
  (equivariant by `isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter`), both
  read in the pushforward along `j` through
  `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`.

The square is the square
`regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap` on `L`,
carried to invariant pushforwards by `invariantPushforwardMap_comp`, and moved past the quotient
by the naturality of `toInvariantPushforwardPullbackComp`
(`toInvariantPushforwardPullbackComp_comp_invariantPushforwardMap`) and its compatibility with
base change (`toInvariantPushforwardPullbackComp_pullbackPushforwardBaseChange`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 3.2.3 (the boundary atlas) and A.6.2 (the orientation sheaf
  of a manifold and its boundary map), as context.
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- The inclusion `i_I : ∂V_I → V_I` maps the open `footprintInter I J` of the regular footprint
of the boundary atlas into the open `footprintInter I J` of `V_I`, since it keeps each point of
`X`. -/
theorem mapsTo_footprintBoundaryInclusion_footprintInter (I J : Finset A) :
    Set.MapsTo (𝒜.footprintBoundaryInclusion I)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J)
      (𝒜.footprintInter I J) := by
  intro y hy
  rw [SetLike.mem_coe, mem_footprintInter] at hy ⊢
  rw [coe_footprintBoundaryInclusion_apply]
  exact 𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas J ⟨_, hy⟩

/-- **The inclusion `U'_I → U_I`** of the open `footprintInter I J` of the regular footprint of
the boundary atlas into the open `footprintInter I J` of `V_I`, in `TopCat`: the restriction of
the inclusion `footprintBoundaryInclusion I : ∂V_I → V_I`. -/
noncomputable def footprintInterBoundaryInclusion (I J : Finset A) :
    TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J) ⟶
      TopCat.of (𝒜.footprintInter I J) :=
  ofHom ((𝒜.footprintBoundaryInclusion I).restrictMapsTo
    (𝒜.mapsTo_footprintBoundaryInclusion_footprintInter I J))

theorem footprintInterBoundaryInclusion_def (I J : Finset A) :
    𝒜.footprintInterBoundaryInclusion I J =
      ofHom ((𝒜.footprintBoundaryInclusion I).restrictMapsTo
        (𝒜.mapsTo_footprintBoundaryInclusion_footprintInter I J)) :=
  (rfl)

/-- The inclusion `footprintInterBoundaryInclusion I J` is `footprintBoundaryInclusion I` on
points. -/
theorem coe_footprintInterBoundaryInclusion_apply (I J : Finset A)
    (y : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J)) :
    (𝒜.footprintInterBoundaryInclusion I J y : 𝒜.footprint I) =
      𝒜.footprintBoundaryInclusion I y := by
  rw [footprintInterBoundaryInclusion_def, ConcreteCategory.hom_ofHom,
    ContinuousMap.coe_restrictMapsTo_apply]

/-- **The square of the footprint maps over `U_I`**: the footprint map `q' : P' → U'_I` of the
boundary atlas followed by the inclusion `U'_I → U_I` is the inclusion
`ι_P = regZeroSetOverlapBoundaryAtlasInclusion J I` followed by the footprint map `q : P → U_I`. -/
theorem ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion (I J : Finset A) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I)) ≫
        𝒜.footprintInterBoundaryInclusion I J =
      𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    coe_footprintInterBoundaryInclusion_apply, Opens.coe_ofHomRestrictPreimage_apply,
    Opens.coe_ofHomRestrictPreimage_apply, coe_regZeroSetOverlapBoundaryAtlasInclusion_apply]
  exact 𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion_apply I z

/-- **The square of `ι_L` and the footprint maps to `U_I`**, for `I ⊆ J`: the footprint map
`p' ≫ q' : L' → U'_I` of the boundary atlas followed by the inclusion `U'_I → U_I` is the
inclusion `ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` followed by `p ≫ q : L → U_I`. -/
theorem regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion
    {I J : Finset A} (h : I ⊆ J) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))) ≫
        𝒜.footprintInterBoundaryInclusion I J =
      𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J ≫ 𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) := by
  rw [Category.assoc, ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion,
    reassoc_of% 𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h]

open SymplecticGeometry.EquivariantStructure in
/-- **The boundary square over `U_I` on invariant sections, up to the quotient by the kernel of
`Γ_J → Γ_I`.** Let `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I)` nonzero, and write
`T` for the map of `Γ_J`-invariant pushforwards along `p ≫ q : L → U_I` induced by
`regZeroSetOverlapSliceOrientationIso k h`, followed by the inverse of
`invariantPushforwardPullbackCompIso` to the `Γ_I`-invariant pushforward along `q : P → U_I` of
the restriction to `P` of `o_(X_I^reg) ⊗ o(E_I)^∨`, and `T'` for the same map of the boundary
atlas. Then `T`, followed by the map of `Γ_I`-invariant pushforwards along `q` induced by the
restriction to `P` of the raw boundary map `regZeroSetOrientationSheafBoundaryMap k I` and the base
change morphism of the square of `ι_P`, read in the pushforward along `j : U'_I → U_I` through
`invariantPushforwardPushforwardIsoOfComm`, is the map of `Γ_J`-invariant pushforwards along
`p ≫ q` induced by the boundary map `regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf`,
read in the same way, followed by the pushforward of `T'` along `j`. There is no sign. -/
theorem invariantPushforwardPullbackCompIso_inv_comp_regZeroSetOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    (EquivariantStructure.invariantPushforwardMap
        (𝒜.regZeroSetOverlapHom h ≫
          (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction h)
        (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom
        (𝒜.isHom_regZeroSetOverlapSliceOrientationIso_hom k h) ≫
      (EquivariantStructure.invariantPushforwardPullbackCompIso _ (Finset.restrict₂MonoidHom Γ h)
        (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
        (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
        (𝒜.surjective_regZeroSetOverlapHom h)
        (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h)).inv) ≫
      EquivariantStructure.invariantPushforwardMap
        ((𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetTwistedOrientationSheaf k I))
        (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter k I J) ≫
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).restrict _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regZeroSetAct_map_footprintInter
            J I)).invariantPushforwardPushforwardIsoOfComm
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)
        ((𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I)))
        (𝒜.footprintInterBoundaryInclusion I J)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I)
        (restrictPreimage_restrictAction_apply _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I) _)
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
        (𝒜.ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion I J)).inv =
    EquivariantStructure.invariantPushforwardMap
        (𝒜.regZeroSetOverlapHom h ≫
          (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction h)
        (𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf)
        (𝒜.isHom_regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf) ≫
      ((regZeroSetOverlapSliceOrientationEquivariantStructure
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k h).invariantPushforwardPushforwardIsoOfComm
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
        (𝒜.regZeroSetOverlapHom h ≫
          (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h ≫
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I)))
        (𝒜.footprintInterBoundaryInclusion I J)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
        (regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary h)
        (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction h)
        (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion
          h)).inv ≫
      (Sheaf.pushforward _ (𝒜.footprintInterBoundaryInclusion I J)).map
        (EquivariantStructure.invariantPushforwardMap
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h ≫
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J).ofHomRestrictPreimage
                (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I)))
            (regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso
              k h).hom
            (isHom_regZeroSetOverlapSliceOrientationIso_hom
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k h) ≫
          (EquivariantStructure.invariantPushforwardPullbackCompIso _
            (Finset.restrict₂MonoidHom Γ h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom_restrictAction h) _
            (restrictPreimage_restrictAction_apply _
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
              _)
            (Finset.surjective_restrict₂MonoidHom Γ h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isOpenMap_regZeroSetOverlapHom h)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.surjective_regZeroSetOverlapHom h)
            (exists_restrictAction_eq_of_regZeroSetOverlapHom_eq
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary h)).inv) := by
  have hC := (EquivariantStructure.invariantPushforwardPullbackCompIso
    ((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
      (𝒜.mapsTo_regZeroSetAct_map_footprintInter J I))
    (Finset.restrict₂MonoidHom Γ h)
    (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
    (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
    (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
    (𝒜.surjective_regZeroSetOverlapHom h)
    (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h)).inv_hom_id
  rw [EquivariantStructure.invariantPushforwardPullbackCompIso_hom] at hC
  -- the inverse of the quotient isomorphism of the boundary atlas, moved to the left side
  rw [Functor.map_comp, ← Functor.mapIso_inv]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, Functor.mapIso_hom,
    EquivariantStructure.invariantPushforwardPullbackCompIso_hom]
  -- the quotient and the base change morphism of the square of `ι_L`, `ι_P`, `p` and `p'`
  have hBC := (Iso.eq_inv_comp _).2
    (EquivariantStructure.toInvariantPushforwardPullbackComp_pullbackPushforwardBaseChange
      (e₀ := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).restrict _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regZeroSetAct_map_footprintInter
            J I))
      (π := Finset.restrict₂MonoidHom Γ h)
      (hp := 𝒜.regZeroSetOverlapHom_restrictAction h)
      (hp₀ := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom_restrictAction h)
      (hi := 𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
      (hi' := 𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I)
      (hsq := 𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)
      (hq := restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
      (hq₀ := restrictPreimage_restrictAction_apply _
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I) _)
      (hsq' := 𝒜.ofHomRestrictPreimage_comp_footprintInterBoundaryInclusion I J)).symm
  rw [← Category.assoc, ← Iso.comp_inv_eq] at hBC
  rw [← hBC]
  simp only [Category.assoc]
  -- the naturality of the quotient in the restricted raw boundary map
  rw [← EquivariantStructure.toInvariantPushforwardPullbackComp_comp_invariantPushforwardMap_assoc,
    reassoc_of% hC]
  -- both sides as one map of invariant pushforwards, read through the same identification
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [pushforward_map_invariantPushforwardMap_comp_invariantPushforwardPushforwardIsoOfComm_hom,
    Iso.inv_hom_id_assoc]
  rw [← EquivariantStructure.invariantPushforwardMap_comp,
    ← EquivariantStructure.invariantPushforwardMap_comp,
    ← EquivariantStructure.invariantPushforwardMap_comp]
  -- the square on `L`
  congr 1
  exact 𝒜.regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    k h hf

end TauCeti.ImplicitAtlasWithBoundary

end
