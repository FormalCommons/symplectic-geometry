/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientationBoundaryMap
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pushforward

/-!
# The boundary map of the orientation sheaf of a chart

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1) and `I` a finite set of indices. Write `∂V_I` for the regular footprint of the
boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon, Definition 3.2.3) at
`I`, which is `V_I ∩ ∂X` read in `∂X` (`TauCeti.ImplicitAtlasWithBoundary.footprint_boundaryAtlas`),
`i_I : ∂V_I → V_I` for its inclusion, `𝓛_I` for the orientation sheaf `chartOrientationSheaf` of
the chart at `I` and `𝓛^∂_I` for that of the boundary atlas. This file defines the boundary map
`δ'_I : 𝓛_I ⟶ (i_I)_* 𝓛^∂_I` of the chart orientation sheaves (Pardon, Section 4.1).

It is built from the boundary map of the orientation sheaf of the regular locus `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap`, from Pardon's
Definition A.6.2), into the pushforward along the inclusion `j_I` of the regular locus of the
boundary atlas, in four steps:

* restriction to the regular zero set `Z_I`: the pullback along `Z_I → X_I^reg`, followed by the
  base change morphism `TopCat.Sheaf.pullbackPushforwardBaseChange` of the square formed by `j_I`,
  its restriction `j'_I` from the regular zero set `Z^∂_I` of the boundary atlas to `Z_I`
  (`regZeroSetBoundaryAtlasInclusion`) and the two inclusions of the regular zero sets;
* the twist by the orientation line `k ⊗ o_(E_I)`, with the identity on the twist, followed by the
  identification of the twist of `(j'_I)_*` with the pushforward of the twist;
* the passage to `Γ_I`-invariants of the pushforward to `V_I`
  (`SymplecticGeometry.EquivariantStructure.invariantPushforwardMap`), which needs the equivariance
  of the map before it (`isHom_regZeroSetOrientationSheafBoundaryMap`);
* the comparison `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIsoOfComm`
  of the invariants of the pushforward of `(j'_I)_*` to `V_I` with `(i_I)_* 𝓛^∂_I`, for the square
  of footprint maps `regZeroSetFootprint_comp_footprintBoundaryInclusion`.

Call the result the raw map `δ_I`. The boundary map is `δ'_I = (-1)^(e_I) δ_I`, for
`e_I = dim E_I`, the sign that makes the maps of the charts agree on overlaps. Pardon leaves this
sign implicit. Where `regLocusDim I = 0` the raw map on `X_I^reg` is zero, and so is `δ'_I`
(`chartOrientationSheafBoundaryMap_of_eq_zero`).

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.footprintBoundaryInclusion I`: the inclusion `i_I`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationSheafBoundaryMap k I`: the raw boundary
  map before the passage to invariants, a morphism of sheaves on `Z_I`, with its equivariance
  `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOrientationSheafBoundaryMap`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafBoundaryMap k I`: the boundary map
  `δ'_I`, with `chartOrientationSheafBoundaryMap_def`.
* `stalkFunctor_map_pullback_regLocusOrientationSheafBoundaryMap_comp_baseChange`:
  the first of the four steps on stalks at the points of `Z^∂_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory TopologicalSpace Opposite TopCat

open scoped Manifold TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point of the regular footprint `∂V_I` of the boundary atlas lies in the regular footprint
`V_I` of `𝒜`. -/
theorem coe_mem_footprint_of_mem_footprint_boundaryAtlas (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I) :
    ((y : bd) : X) ∈ 𝒜.footprint I := by
  have e : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I =
      𝒜.boundaryAtlas.footprint I := by
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary]
  exact (Set.ext_iff.1 (𝒜.footprint_boundaryAtlas I) _).1 (e ▸ y.property)

/-- **The inclusion `i_I : ∂V_I → V_I`** of the regular footprint of the boundary atlas at `I`,
a subset of `∂X`, into the regular footprint of `𝒜`, sending a point to itself in `X`. -/
def footprintBoundaryInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I, 𝒜.footprint I) where
  toFun y := ⟨(y : bd), 𝒜.coe_mem_footprint_of_mem_footprint_boundaryAtlas I y⟩
  continuous_toFun := by fun_prop

/-- The inclusion `i_I` sends a point to itself. -/
@[simp]
theorem coe_footprintBoundaryInclusion_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I) :
    (𝒜.footprintBoundaryInclusion I y : X) = (y : bd) :=
  (rfl)

/-- The inclusion `j_I` of the regular locus of the boundary atlas into `X_I^reg` maps the
regular zero set `Z^∂_I` of the boundary atlas into the regular zero set `Z_I` of `𝒜`. -/
theorem regLocusBoundaryAtlasInclusion_mem_regZeroSet (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    𝒜.regLocusBoundaryAtlasInclusion I z ∈ 𝒜.regZeroSet I := by
  rw [ImplicitAtlas.Core.mem_regZeroSet, coe_regLocusBoundaryAtlasInclusion_apply]
  refine 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 ?_
  simpa only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] using
    (ImplicitAtlas.Core.mem_regZeroSet _).1 z.property

/-- **The inclusion `j'_I : Z^∂_I → Z_I`** of the regular zero set of the boundary atlas at `I`
into that of `𝒜`, the restriction of `j_I` (`regLocusBoundaryAtlasInclusion`). -/
def regZeroSetBoundaryAtlasInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I, 𝒜.regZeroSet I) where
  toFun z := ⟨𝒜.regLocusBoundaryAtlasInclusion I z,
    𝒜.regLocusBoundaryAtlasInclusion_mem_regZeroSet I z⟩
  continuous_toFun := by fun_prop

/-- The inclusion `j'_I` is `j_I` on points. -/
@[simp]
theorem coe_regZeroSetBoundaryAtlasInclusion_apply (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    (𝒜.regZeroSetBoundaryAtlasInclusion I z : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I z :=
  (rfl)

/-- The square of the inclusions of the regular zero sets into the regular loci, with `j_I` and
`j'_I`, commutes. -/
theorem ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) ≫
        ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) :=
  (rfl)

/-- **The inclusion `j'_I` is equivariant**: it intertwines the actions of `g ∈ Γ_I` on the
regular zero sets. -/
theorem regZeroSetBoundaryAtlasInclusion_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (z : TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) :
    ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)
        (restrictAction
          (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regZeroSet I) g z) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z) := by
  refine Subtype.ext ?_
  simp only [ConcreteCategory.hom_ofHom, coe_regZeroSetBoundaryAtlasInclusion_apply]
  exact (congrArg (𝒜.regLocusBoundaryAtlasInclusion I)
    (restrictAction_apply_coe
      (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
      _ _ _ g z)).trans
    ((𝒜.regLocusBoundaryAtlasInclusion_act I g z).trans
      (restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus I)) _ _
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (𝒜.regZeroSetBoundaryAtlasInclusion I z)).symm)

/-- **The square of footprint maps commutes**: the footprint map `Z^∂_I → ∂V_I` of the boundary
atlas followed by `i_I` is `j'_I` followed by the footprint map `Z_I → V_I` of `𝒜`. -/
theorem regZeroSetFootprint_comp_footprintBoundaryInclusion (I : Finset A) :
    ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I) ≫
        ofHom (𝒜.footprintBoundaryInclusion I) =
      ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) ≫ ofHom (𝒜.regZeroSetFootprint I) := by
  -- the core of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` is that of `𝒜.boundaryAtlas`, which
  -- `simp` cannot rewrite under the dependent pairs, so the claim is proved for any equal core
  have key : ∀ (c : type_of% 𝒜.boundaryAtlas.toCore) (hc : c = 𝒜.boundaryAtlas.toCore)
      (y : 𝒜.boundary I) (hy : y ∈ kuranishiZeroSet c.kuranishi ∅ I),
      (c.baseHomeomorph (c.footprintMap (Finset.empty_subset I) ⟨y, hy⟩) : X) =
        𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I)
          ⟨y, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (hc ▸ hy)⟩) := by
    rintro c rfl y hy
    rw [coe_baseHomeomorph_boundaryAtlas, coe_footprintMap_boundaryAtlas]
  ext z
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    coe_footprintBoundaryInclusion_apply, ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    coe_regZeroSetBoundaryAtlasInclusion_apply, coe_regLocusBoundaryAtlasInclusion_apply]
  exact key _ (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary _) _ _

variable (k : Type w) [CommRing k]

/-- **The restriction to `Z_I` of the boundary map on stalks.** At a point `z` of the regular zero
set `Z^∂_I` of the boundary atlas, the pullback to `Z_I` of `regLocusOrientationSheafBoundaryMap`
followed by the base change morphism of the square
`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, read on the stalks at `j'_I z` and then at
`z` through `TopCat.Presheaf.stalkPushforward` and `TopCat.Sheaf.stalkPullbackIso`, is the map of
`regLocusOrientationSheafBoundaryMap` on the stalks at `j'_I z` in `X_I^reg`, read at `z` in the
regular locus of the boundary atlas through `TopCat.Presheaf.stalkSpecializes` and
`TopCat.Presheaf.stalkPushforward`. -/
@[reassoc]
theorem stalkFunctor_map_pullback_regLocusOrientationSheafBoundaryMap_comp_baseChange
    (k : Type w) [CommRing k] (I : Finset A)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Presheaf.stalkFunctor _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).map
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange _
            (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _).hom ≫
        Presheaf.stalkPushforward _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)))).obj
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))).presheaf z ≫
        (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)))
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) z).inv =
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
          (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)).inv ≫
        (Presheaf.stalkFunctor _ _).map (𝒜.regLocusOrientationSheafBoundaryMap k I).hom ≫
        Presheaf.stalkSpecializes _ (specializes_of_eq
          (x := ofHom (𝒜.regLocusBoundaryAtlasInclusion I) (ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I)) z))
          (y := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I))
            (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I) z)) (by
          rw [← ConcreteCategory.comp_apply,
            𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I,
            ConcreteCategory.comp_apply])) ≫
        Presheaf.stalkPushforward _ _ _ _ := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app,
    ← Sheaf.stalkPullbackIso_inv_naturality_assoc]
  -- the two sides differ only in proofs: the specializations of the two points
  congr 1

/-- **The raw boundary map on the regular zero set** `Z_I`, before the passage to invariants: the
boundary map `regLocusOrientationSheafBoundaryMap` of the orientation sheaf of `X_I^reg`, pulled
back to `Z_I` and followed by the base change morphism of the square
`ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, then twisted by the orientation line
`k ⊗ o_(E_I)` with the identity on the twist, and read in the pushforward along `j'_I` of the
twisted sheaf of the boundary atlas. It is a morphism from `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` to
the pushforward along `j'_I` of the same sheaf for the boundary atlas on `Z^∂_I`. -/
def regZeroSetOrientationSheafBoundaryMap (I : Finset A) :
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) ⟶
      (Sheaf.pushforward _ (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) :=
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
        (Sheaf.pullbackPushforwardBaseChange _
          (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _) ≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.map (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)))
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) _ _).hom.app _

theorem regZeroSetOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.regZeroSetOrientationSheafBoundaryMap k I =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
              (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
            (Sheaf.pullbackPushforwardBaseChange _
              (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _) ≫
        (Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.map (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)))
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) _ _).hom.app _ :=
  (rfl)

/-- **The raw boundary map on `Z_I` is `Γ_I`-equivariant**, from the equivariant sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` (`regZeroSetOrientationEquivariantStructure`) to the
pushforward along `j'_I` of that of the boundary atlas. -/
theorem isHom_regZeroSetOrientationSheafBoundaryMap (I : Finset A) :
    EquivariantStructure.IsHom (𝒜.regZeroSetOrientationEquivariantStructure k I)
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).pushforward (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I))
        (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))
      (𝒜.regZeroSetOrientationSheafBoundaryMap k I) := by
  have h := (𝒜.isHom_regLocusOrientationSheafBoundaryMap k I).restrict (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I)
  simp only [EquivariantStructure.restrict_def] at h
  have h' := ((h.comp (EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app _
      (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
      (𝒜.regLocusBoundaryAtlasInclusion_act I)
      (ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _
        (𝒜.mapsTo_regLocusAct_regZeroSet I))
      (ofHom_subtypeVal_restrictAction
        (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)) _ _
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regZeroSet I))
      (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)).comp
    (EquivariantStructure.IsHom.sheafPushforwardContinuousCompSheafComposeIso_hom_app_twist _ _
      (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I))
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    EquivariantStructure.restrict_def, EquivariantStructure.restrict_def,
    regZeroSetOrientationSheafBoundaryMap_def]
  exact h'

/-- **The boundary map of the orientation sheaf of the chart at `I`**, the morphism
`δ'_I : 𝓛_I ⟶ (i_I)_* 𝓛^∂_I` from the orientation sheaf `chartOrientationSheaf 𝒜 k I` of the
chart to the pushforward along `i_I : ∂V_I → V_I` of that of the boundary atlas. It is
`(-1)^(e_I)`, for `e_I = dim E_I`, times the raw map: the map on `Γ_I`-invariants of the
pushforwards to `V_I` induced by the equivariant map `regZeroSetOrientationSheafBoundaryMap`,
read in `(i_I)_* 𝓛^∂_I` through `invariantPushforwardPushforwardIsoOfComm`. Pardon's boundary map
(Section 4.1) carries no explicit sign. -/
def chartOrientationSheafBoundaryMap (I : Finset A) :
    𝒜.chartOrientationSheaf k I ⟶
      (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I) :=
  ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
    (eqToHom (𝒜.chartOrientationSheaf_def k I) ≫
      EquivariantStructure.invariantPushforwardMap (ofHom (𝒜.regZeroSetFootprint I))
        (𝒜.regZeroSetFootprint_restrictAction I) _
        (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) ≫
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).invariantPushforwardPushforwardIsoOfComm
        (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
        (ofHom (𝒜.footprintBoundaryInclusion I))
        (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_restrictAction I)
        (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I)).inv ≫
      (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).map
        (eqToHom
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def k I).symm))

theorem chartOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.chartOrientationSheafBoundaryMap k I =
      ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α)) •
        (eqToHom (𝒜.chartOrientationSheaf_def k I) ≫
          EquivariantStructure.invariantPushforwardMap (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) _
            (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) ≫
          ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
              k I).invariantPushforwardPushforwardIsoOfComm
            (ofHom (𝒜.regZeroSetBoundaryAtlasInclusion I)) (ofHom (𝒜.regZeroSetFootprint I))
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))
            (ofHom (𝒜.footprintBoundaryInclusion I))
            (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint_restrictAction I)
            (𝒜.regZeroSetFootprint_restrictAction I)
            (𝒜.regZeroSetFootprint_comp_footprintBoundaryInclusion I)).inv ≫
          (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).map
            (eqToHom
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf_def k I).symm)) :=
  (rfl)

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
raw boundary map on `Z_I` is zero, since the boundary map of the orientation sheaf of `X_I^reg`
is (`regLocusOrientationSheafBoundaryMap_of_eq_zero`). -/
theorem regZeroSetOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regZeroSetOrientationSheafBoundaryMap k I = 0 := by
  -- instance search does not see that these functors preserve zero morphisms at the spaces of
  -- this statement, so these facts are stated for arbitrary spaces
  have h₁ : ∀ (Y Z : TopCat.{w}) (f : Y ⟶ Z) (F G : Z.Sheaf (ModuleCat.{w} k)),
      (Sheaf.pullback _ f).map (0 : F ⟶ G) = 0 :=
    fun _ _ _ _ _ ↦ Functor.map_zero _ _ _
  have h₂ : ∀ (Y : TopCat.{w}) (L : ModuleCat.{w} k) (F G : Y.Sheaf (ModuleCat.{w} k)),
      (sheafCompose _ (ihom L)).map (0 : F ⟶ G) = 0 := by
    intro Y L F G
    ext U : 4
    simp
  have h : (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))).map
        (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
      (Sheaf.pullbackPushforwardBaseChange _
        (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)).app _ = 0 := by
    rw [𝒜.regLocusOrientationSheafBoundaryMap_of_eq_zero k I hf, h₁,
      Limits.zero_comp]
  rw [regZeroSetOrientationSheafBoundaryMap_def, h, h₂]
  exact Limits.zero_comp

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
boundary map of the orientation sheaf of the chart at `I` is zero. -/
theorem chartOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.chartOrientationSheafBoundaryMap k I = 0 := by
  -- see `regZeroSetOrientationSheafBoundaryMap_of_eq_zero`
  have h : ∀ (Y Z : TopCat.{w}) (f : Y ⟶ Z) (F G : Y.Sheaf (ModuleCat.{w} k)),
      (Sheaf.pushforward _ f).map (0 : F ⟶ G) = 0 :=
    fun _ _ _ _ _ ↦ Functor.map_zero _ _ _
  rw [chartOrientationSheafBoundaryMap_def,
    ← EquivariantStructure.invariantPushforwardMap_unique _ _
      (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I) 0
      (by rw [𝒜.regZeroSetOrientationSheafBoundaryMap_of_eq_zero k I hf, h,
        Limits.comp_zero, Limits.zero_comp])]
  simp

end TauCeti.ImplicitAtlasWithBoundary

end
