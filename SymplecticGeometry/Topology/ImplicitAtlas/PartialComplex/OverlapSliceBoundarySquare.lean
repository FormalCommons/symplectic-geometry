/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceBoundaryAtlas
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.OrientationSheaf
import SymplecticGeometry.Topology.Sheaves.BaseChange.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose

/-!
# The boundary square of the orientation isomorphism over the zeros above `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary, `𝒜' = 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`
its boundary atlas and `I ⊆ J`. Keep the notation of
`PartialComplex/OverlapSliceOrientation.lean` and `PartialComplex/OverlapSliceBoundaryAtlas.lean`:
`L ⊆ Z_J` and `P ⊆ Z_I` are the zeros whose footprint lies in `V_I ∩ V_J`, `p : L → P` the
footprint map, `c : L → Y_IJ` the inclusion in the slice `Y_IJ = regLocusSlice h`,
`ψ : Y_IJ → X_I^reg` the footprint map of the slice, `L'`, `P'`, `p'`, `c'`, `Y'_IJ`, `ψ'` the same
objects of `𝒜'`, and `ι_L : L' → L`, `ι_P : P' → P`, `ι_Y : Y'_IJ → Y_IJ` the inclusions. The
isomorphism `regZeroSetOverlapSliceOrientationIso k h` identifies the sheaf
`𝓞_IJ = Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` on `L` with `p^*` of the restriction to `P` of
`o_(X_I^reg) ⊗ o(E_I)^∨`. This file shows that it commutes with the boundary maps of the two
sheaves, without a sign.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf`:
  where `f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the boundary map
  `𝓞_IJ ⟶ ι_L_* 𝓞'_IJ` of the manifold with boundary `Y_IJ` on `L`. It is the pullback along `c`
  of the change of the charts of `Y_IJ` to the half-space ones, the boundary map
  `orientationSheafBoundaryMap` of `Y_IJ`, the identification
  `regLocusSliceBoundaryOrientationSheafMap` of its boundary with the slice `Y'_IJ` of `𝒜'`, and
  the isomorphism `ψ'^* o_(X'_I^reg) ≅ o_(Y'_IJ)`; then the base change morphism of the square
  `c' ≫ ι_Y = ι_L ≫ c`, all twisted by `k ⊗ o(E_I)`.
* `regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap`: the
  square. The isomorphism, followed by `p^*` of the restriction to `P` of the raw boundary map
  `regZeroSetOrientationSheafBoundaryMap k I` and the base change morphisms of the squares of
  `ι_P` and of `ι_L`, is that boundary map followed by `ι_L_*` of the same isomorphism of `𝒜'`.
* `isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter`: the restriction to `P`
  of the raw boundary map, followed by the base change morphism of the square of `ι_P`, is
  `Γ_I`-equivariant.
* `isHom_regZeroSetOverlapSliceOrientationSheafBoundaryMap`: the boundary map is
  `Γ_J`-equivariant, from `regZeroSetOverlapSliceOrientationEquivariantStructure` to the
  pushforward along `ι_L` of the same structure of `𝒜'`, since the raw boundary map, the base
  change morphisms and the isomorphisms are.

The square follows from the untwisted square on the slice of `Boundary/Slice/Footprint.lean`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap`),
pulled back along `c`, and from the untwisted square on `L`
(`regZeroSetOverlapSliceMap_pullback_regLocusOrientationSheafBoundaryMap_eq`), which compares two
ways of pasting base change squares through the cube over `ι_L` and `j_I`
(`TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq`), as the proof of
`regZeroSetFootprintBoundarySliceOrientationSheafMap_eq_pullback_map` does on the parts `W_IJ`.
The twist by `k ⊗ o(E_I)` is moved past the pullbacks and the base change morphisms as in the
proof of `regZeroSetSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap`.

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

/-- **The untwisted boundary square on the zeros above `V_I ∩ V_J`**, for `I ⊆ J`. Write
`δ_I = regLocusOrientationSheafBoundaryMap k I`, `ι : P → Z_I` and `j : Z_I → X_I^reg` for the
inclusions and `K : c^* ψ^* ⟶ p^* ι^* j^*` for the identification of iterated pullbacks along the
square `regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint` (and `K'` for that of
`𝒜'`). Then `c^*` of `ψ^* δ_I` and of the base change morphism of the square of `ψ`, `ψ'` and
the inclusions of the boundary atlas, followed by the base change morphism of the square
`c' ≫ ι_Y = ι_L ≫ c` and by `ι_L_* K'`, is `K` followed by `p^*` of the restriction to `P` of
the untwisted raw boundary map `regZeroSetOrientationSheafUntwistedBoundaryMap k I` and of the
base change morphism of the square of `ι_P`, and by the base change morphism of the square of
`ι_L`, `ι_P`, `p` and `p'`. -/
theorem regZeroSetOverlapSliceMap_pullback_regLocusOrientationSheafBoundaryMap_eq
    {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))).map
            (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)).app
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app _ ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint
            𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
            h)).hom.app _ ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _)) =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)).hom.app _ ≫
      (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).map
            (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app _) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app _ := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [regZeroSetOrientationSheafUntwistedBoundaryMap_def]
  dsimp only [regZeroSetOrientationSheaf, Functor.comp_obj]
  simp only [Functor.map_comp, Category.assoc]
  -- move `δ_I` to the front of the right side
  rw [← Sheaf.map_pullbackCompIsoOfEq_inv_naturality_assoc,
    ← Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
  congr 1
  -- paste the squares of `ι_P` and of the inclusions `P → Z_I → X_I^reg` into one square
  have hQ := Sheaf.pullbackPushforwardBaseChange_comp_app (ModuleCat.{w} k)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm
    (𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I)
    (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))
  have hQp := congrArg (fun φ ↦ (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
    (φ ≫ (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _))) hQ
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at hQp
  -- `erw`: the identity is that of an object written with a composite functor
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hQp
  simp only [Functor.map_comp] at hQp
  rw [← reassoc_of% hQp]
  rw [Sheaf.pullbackPushforwardBaseChange_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  -- the two pastings of base change squares through the cube over `ι_L` and `j_I`
  have cube := Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq (ModuleCat.{w} k)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)
    (show (ofHom (ContinuousMap.subtypeVal _) ≫ ofHom (ContinuousMap.subtypeVal _)) ≫ _ = _ from
      by rw [Category.assoc, 𝒜.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I,
        reassoc_of% (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm])
    (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h).symm
    (regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
      h).symm
    (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))
  rw [Sheaf.pullbackCompIsoOfComm_symm_hom_app
      (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h).symm,
    Sheaf.pullbackCompIsoOfComm_symm_hom_app
      (regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary h).symm]
  simp only [Sheaf.pullbackCompIsoOfComm_inv_app, Category.assoc] at cube ⊢
  exact cube.symm

/-- **The raw boundary map on `P`, with its twist moved out.** On the preimage `P` of
`footprintInter I J` in `Z_I`, with inclusion `s : P → Z_I`, the move of the twist by
`k ⊗ o(E_I)` past `s^*`, followed by `s^*` of the raw boundary map
`regZeroSetOrientationSheafBoundaryMap k I` and the base change morphism of the square of the
inclusion `ι_P : P' → P` of the boundary atlas, is the twist of `s^*` of the untwisted raw
boundary map followed by the same base change morphism, then the move of the twist past
`ι_P_*`, and `ι_P_*` of the move of the twist past the pullback along `P' → Z'_I`. -/
theorem pullbackSheafComposeIso_inv_app_comp_regZeroSetOrientationSheafBoundaryMap
    (I J : Finset A) :
    (Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))))).inv.app (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
      (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetTwistedOrientationSheaf k I) =
    (sheafCompose _ 𝕆ₑ[k, E] I).map
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafUntwistedBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) ≫
      (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I) _).hom ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map
        ((Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (ofHom (ContinuousMap.subtypeVal
          ((Opens.map
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint I))).obj
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintInter I J) :
            Set (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet I))))).inv.app
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationSheaf k I)) := by
  rw [regZeroSetOrientationSheafBoundaryMap_def, Functor.map_comp, Category.assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app,
    Functor.map_comp, Category.assoc]
  rfl

open SymplecticGeometry.IsNormalCoordinate in
/-- **The boundary map of the slice `Y_IJ` on the zeros above `V_I ∩ V_J`**, for `I ⊆ J` where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero. It is the morphism from
`𝓞_IJ = Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` to the pushforward along
`ι_L = regZeroSetOverlapBoundaryAtlasInclusion I J` of the same sheaf `𝓞'_IJ` of the boundary
atlas: the pullback along `c` of the change of the charts of `Y_IJ` to those of its normal
coordinate read for the half-space models (`orientationSheaf_congr`), the boundary map
`orientationSheafBoundaryMap` of `Y_IJ` for them, the identification
`regLocusSliceBoundaryOrientationSheafMap` of the boundary of `Y_IJ` with the slice `Y'_IJ` of the
boundary atlas, and `ι_Y_*` of the isomorphism `ψ'^* o_(X'_I^reg) ≅ o_(Y'_IJ)` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`; then the base change morphism of the square
`c' ≫ ι_Y = ι_L ≫ c`; all twisted by `k ⊗ o(E_I)`, and read in `ι_L_*` of the twist. -/
noncomputable def regZeroSetOverlapSliceOrientationSheafBoundaryMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceOrientationSheaf k h ⟶
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationSheaf k h) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  (sheafCompose _ 𝕆ₑ[k, E] I).map
      ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
          ((eqToHom (orientationSheaf_congr k
              (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
                (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
              (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
              (𝒜.isNormalCoordinate_regLocusSlice h)
              (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)) ≫
            (letI :=
              (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
            orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
                (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
              𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf)) ≫
            (Sheaf.pushforward (ModuleCat.{w} k)
                (ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
              (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                (modelWithCornersHalfSpaceOrSelf
                  (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
                (isLocalHomeomorph_regLocusSliceFootprint
                  𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
                  h)).hom) ≫
        (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app
          _) ≫
    (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
      _).hom

open SymplecticGeometry.IsNormalCoordinate in
/-- `regZeroSetOverlapSliceOrientationSheafBoundaryMap` is the twist of the pullback along `c` of
the boundary map of `Y_IJ` read on `Y'_IJ`, followed by the base change morphism of the square of
`c`, `c'`, `ι_L` and `ι_Y`, and read in the pushforward along `ι_L` of the twist. -/
theorem regZeroSetOverlapSliceOrientationSheafBoundaryMap_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
      letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
        h).chartedSpace
      (sheafCompose _ 𝕆ₑ[k, E] I).map
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
              ((eqToHom (orientationSheaf_congr k
                  (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
                    (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
                  (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
                  (𝒜.isNormalCoordinate_regLocusSlice h)
                  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)) ≫
                (letI :=
                  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
                orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
                    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
                  𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf)) ≫
                (Sheaf.pushforward (ModuleCat.{w} k)
                    (ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
                  (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                    (modelWithCornersHalfSpaceOrSelf
                      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                    (modelWithCornersHalfSpaceOrSelf
                      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
                    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
                    (isLocalHomeomorph_regLocusSliceFootprint
                      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
                      h)).hom) ≫
            (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
              (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm).app
              _) ≫
        (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
          _).hom :=
  (rfl)

/-- **The boundary square of the orientation isomorphism over `V_I ∩ V_J`.** Let `I ⊆ J` with
`f = halfSpaceFunctionalOrZero (regLocusDim I)` nonzero. The isomorphism
`regZeroSetOverlapSliceOrientationIso k h`, followed by the pullback along `p` of the restriction
to `P` of the raw boundary map `regZeroSetOrientationSheafBoundaryMap k I` (without the sign of
`chartOrientationSheafBoundaryMap`), the base change morphism of the square of `ι_P` and the
inclusions into `Z_I`, `Z'_I`, and the base change morphism of the square
`p' ≫ ι_P = ι_L ≫ p`, is the boundary map `regZeroSetOverlapSliceOrientationSheafBoundaryMap` of
`Y_IJ` on `L` followed by the pushforward along `ι_L` of the same isomorphism of the boundary
atlas. There is no sign. -/
theorem regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom ≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
          ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))).map
            (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app _) ≫
        (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app _ =
      𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf ≫
        (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso
            k h).hom := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  -- the left side: move the twist out past the raw boundary map and the base change morphisms
  rw [regZeroSetOverlapSliceOrientationIso_hom]
  simp only [Category.assoc]
  -- `erw`: the sheaves on `P` are written through `TopCat.of` of its carrier on one side only,
  -- so `rw` does not see the factors along `p` as composable (see also below)
  erw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h))]
  erw [𝒜.pullbackSheafComposeIso_inv_app_comp_regZeroSetOrientationSheafBoundaryMap k I J]
  -- the twist moved past the pullback along `p` and the base change morphism of `ι_L`, `ι_P`
  have hB : ∀ {G H H'} (Y : G ⟶ (Sheaf.pushforward (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).obj H)
      (Z : (sheafCompose _ 𝕆ₑ[k, E] I).obj H ⟶ H'),
      (Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I (𝒜.regZeroSetOverlapHom h)).inv.app G ≫
          (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
            ((sheafCompose _ 𝕆ₑ[k, E] I).map Y ≫
              (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
                (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I) H).hom ≫
              (Sheaf.pushforward (ModuleCat.{w} k)
                (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)).map Z) ≫
          (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app H' =
        (sheafCompose _ 𝕆ₑ[k, E] I).map
            ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map Y ≫
              (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
                (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)).app H) ≫
          (Sheaf.pushforwardSheafComposeIso 𝕆ₑ[k, E] I
            (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J) _).hom ≫
          (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
            ((Sheaf.pullbackSheafComposeIso 𝕆ₑ[k, E] I
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).inv.app H ≫
              (Sheaf.pullback (ModuleCat.{w} k)
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom h)).map Z) := by
    intro G H H' Y Z
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      Sheaf.pullbackPushforwardBaseChange_naturality,
      Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app_assoc]
    simp only [Functor.map_comp, Category.assoc]
  -- `erw`: as above, the sheaves on `P` and `P'` are written in two ways
  erw [hB]
  -- the right side: the boundary map of `Y_IJ` through the footprint map `ψ` (the untwisted
  -- square on the slice), the isomorphism along `ψ'` cancelled against its inverse
  rw [regZeroSetOverlapSliceOrientationSheafBoundaryMap_def,
    ← 𝒜.orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap
      k h hf,
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso_hom]
  have n1 := congrArg (sheafCompose _ 𝕆ₑ[k, E] I).map
    (Sheaf.pullbackPushforwardBaseChange_naturality (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_regZeroSetOverlapSliceMap h).symm
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
        (isLocalHomeomorph_regLocusSliceFootprint
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
          h)).hom)
  have n2 := Sheaf.pushforwardSheafComposeIso_hom_naturality 𝕆ₑ[k, E] I
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
    ((Sheaf.pullback (ModuleCat.{w} k)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
        (isLocalHomeomorph_regLocusSliceFootprint
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
          h)).hom)
  have hL := congrArg (sheafCompose _ 𝕆ₑ[k, E] I).map
    (𝒜.regZeroSetOverlapSliceMap_pullback_regLocusOrientationSheafBoundaryMap_eq k h)
  simp only [Functor.map_comp, Category.assoc] at n1 hL ⊢
  rw [reassoc_of% n1, reassoc_of% n2]
  have n3 : (Sheaf.pushforward (ModuleCat.{w} k)
      (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((sheafCompose _ 𝕆ₑ[k, E] I).map ((Sheaf.pullback (ModuleCat.{w} k)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
            (isLocalHomeomorph_regLocusSliceFootprint
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
              h)).hom)) ≫
      (Sheaf.pushforward (ModuleCat.{w} k) (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)).map
        ((sheafCompose _ 𝕆ₑ[k, E] I).map ((Sheaf.pullback (ModuleCat.{w} k)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
            (isLocalHomeomorph_regLocusSliceFootprint
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
              h)).inv)) = 𝟙 _ := by
    simp only [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n3, ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc, reassoc_of% hL]
  congr 1
  -- gather the twisted factors on the left into one, as `hL` has them on the right; `erw` for
  -- the two ways of writing the sheaves on `P`
  erw [← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I),
    ← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I),
    ← Functor.map_comp_assoc (sheafCompose _ 𝕆ₑ[k, E] I)]
  congr 1
  congr 1
  -- `erw` and `rfl` for the same reason
  erw [Functor.map_comp (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h))]
  simp only [Category.assoc]
  rfl

/-- **The restricted raw boundary map is `Γ_I`-equivariant.** On the preimage `P` of
`footprintInter I J` in `Z_I`, the pullback of the raw boundary map
`regZeroSetOrientationSheafBoundaryMap k I`, followed by the base change morphism of the square of
the inclusion `ι_P : P' → P` and the inclusions into `Z_I`, `Z'_I`, intertwines the restriction
to `P` of `regZeroSetOrientationEquivariantStructure k I` with the pushforward along `ι_P` of the
restriction to `P'` of the same structure of the boundary atlas. -/
theorem isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter (I J : Finset A) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
        (𝒜.mapsTo_regZeroSetAct_map_footprintInter J I))
      (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
          k I).restrict _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regZeroSetAct_map_footprintInter
            J I)).pushforward
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion J I)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I))
      ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).map (𝒜.regZeroSetOrientationSheafBoundaryMap k I) ≫
        (Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm).app
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetTwistedOrientationSheaf k I)) := by
  have hBCP := EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure k I)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_comp_ofHom_subtypeVal J I).symm
    (𝒜.regZeroSetBoundaryAtlasInclusion_restrictAction I)
    (𝒜.ofHom_subtypeVal_regZeroSetOverlapAct J I)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct J I)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I)
  have hR := (𝒜.isHom_regZeroSetOrientationSheafBoundaryMap k I).restrict _
    (𝒜.mapsTo_regZeroSetAct_map_footprintInter J I)
  rw [EquivariantStructure.restrict_def, EquivariantStructure.restrict_def] at hR
  rw [EquivariantStructure.restrict_def, EquivariantStructure.restrict_def]
  exact hR.comp hBCP

/-- **The boundary map of `Y_IJ` on `L` is `Γ_J`-equivariant**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I)` nonzero: it intertwines the action of `Γ_J` on `𝓞_IJ`
(`regZeroSetOverlapSliceOrientationEquivariantStructure`) with its action on the pushforward along
`ι_L` of the same equivariant sheaf of the boundary atlas. By the square
`regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap` it is the
raw boundary map conjugated by the isomorphisms of `𝒜` and of the boundary atlas, all of which are
equivariant (`isHom_regZeroSetOverlapSliceOrientationIso_hom`,
`isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter`, and
`EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app` for the base change morphism of
`ι_L`). -/
theorem isHom_regZeroSetOverlapSliceOrientationSheafBoundaryMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    EquivariantStructure.IsHom (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
      ((regZeroSetOverlapSliceOrientationEquivariantStructure
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
          k h).pushforward (𝒜.regZeroSetOverlapBoundaryAtlasInclusion I J)
        (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J))
      (𝒜.regZeroSetOverlapSliceOrientationSheafBoundaryMap k h hf) := by
  -- the boundary map of `Y_IJ` on `L` is the raw boundary map conjugated by the isomorphisms
  have hsq := 𝒜.regZeroSetOverlapSliceOrientationIso_hom_comp_regZeroSetOrientationSheafBoundaryMap
    k h hf
  rw [← Functor.mapIso_hom, ← Iso.comp_inv_eq, Functor.mapIso_inv] at hsq
  rw [← hsq]
  have h1 := 𝒜.isHom_regZeroSetOverlapSliceOrientationIso_hom k h
  have h2 := ((𝒜.isHom_regZeroSetOrientationSheafBoundaryMap_restrict_footprintInter k I J).comap
    (Finset.restrict₂MonoidHom Γ h)).pullback _ (𝒜.regZeroSetOverlapHom_restrictAction h)
  simp only [EquivariantStructure.restrict_def] at h1 h2
  have h3 := EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app
    (((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure
      k I).pullback _
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.ofHom_subtypeVal_regZeroSetOverlapAct
        J I)).comap (Finset.restrict₂MonoidHom Γ h))
    (𝒜.regZeroSetOverlapHom_comp_regZeroSetOverlapBoundaryAtlasInclusion h)
    (fun g ↦ 𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction J I
      (Finset.restrict₂MonoidHom Γ h g))
    (𝒜.regZeroSetOverlapHom_restrictAction h)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetOverlapHom_restrictAction h)
    (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
  rw [← EquivariantStructure.comap_pushforward] at h3
  have h4 := (isHom_regZeroSetOverlapSliceOrientationIso_hom
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
    k h).inv.pushforward _ (𝒜.regZeroSetOverlapBoundaryAtlasInclusion_restrictAction I J)
  rw [EquivariantStructure.restrict_def] at h4
  exact h1.comp (h2.comp (h3.comp h4))

end TauCeti.ImplicitAtlasWithBoundary

end
