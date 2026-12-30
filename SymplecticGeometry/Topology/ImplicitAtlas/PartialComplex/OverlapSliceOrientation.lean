/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.FootprintOverlap
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.SliceEquivariant
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback

/-!
# The equivariant orientation sheaf of the slice over the zeros above `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`. Write `Z_I`, `Z_J` for the regular zero
sets, `L` for the preimage in `Z_J` of the open `footprintInter J I` of `V_J` (the points of `Z_J`
whose footprint lies in `V_I ∩ V_J`), `P` for the preimage in `Z_I` of `footprintInter I J`, and
`p = TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapHom h : L → P` for the footprint map.
Let `Y_IJ = regLocusSlice h` be the slice of `X_J^reg` over `X_I^reg`, charted as the slice of the
normal coordinate `s_(J∖I)` (`isNormalCoordinate_regLocusSlice`), and
`c = TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceMap h : L → Y_IJ` the inclusion of
`L` in `Y_IJ`, through the part `W_IJ = regZeroSetSlice h` of `Z_J`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationSheaf k h`: the sheaf
  `𝓞_IJ = Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` of `k`-modules on `L`, the pullback along `c` of the
  orientation sheaf of the manifold `Y_IJ`, twisted by the orientation line of `E_I`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationEquivariantStructure k h`:
  its `Γ_J`-equivariant structure, the pullback along `c` of the structure
  `SymplecticGeometry.orientationSheafEquivariantStructure` of `o_(Y_IJ)` for the action of `Γ_J`
  on `Y_IJ`, twisted by `k ⊗ o(E_I)` with `Γ_J` acting through the restriction `Γ_J → Γ_I`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceOrientationIso k h`: the isomorphism
  from `𝓞_IJ` to the pullback along `p` of the restriction to `P` of the sheaf
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` (`regZeroSetTwistedOrientationSheaf`), which is the target of
  `regZeroSetOverlapOrientationIso h`. Inside the twist, it is the pullback along `c` of the
  inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local
  homeomorphism `ψ_C = regLocusSliceFootprint h : Y_IJ → X_I^reg`, followed by the
  identifications of iterated pullbacks for the square
  `regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint`; then the twist is moved past the
  pullbacks along `p` and along `P → Z_I` (`TopCat.Sheaf.pullbackSheafComposeIso`).
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOverlapSliceOrientationIso_hom`: the
  isomorphism is `Γ_J`-equivariant, with `Γ_J` acting on the target through `Γ_J → Γ_I`. Its
  proof composes the equivariance of the steps, as
  `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetSliceNormalOrientationIso_hom` and
  `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOverlapOrientationIso_hom` do.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space) and
  A.6.2 (the orientation sheaf of a manifold), and Section 4.3 (the local computation of the
  partial virtual complexes, whose invariant sections this sheaf receives), as context.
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

/-- For `I ⊆ J`, the inclusion `c` of the preimage `L` of `footprintInter J I` in `Z_J` into the
slice `regLocusSlice h` of `X_J^reg` over `X_I^reg`: the inclusion `regZeroSetOverlapInclusion h`
of `L` into `W_IJ = regZeroSetSlice h`, followed by the inclusion of `W_IJ` into the slice. -/
noncomputable def regZeroSetOverlapSliceMap {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of (𝒜.regLocusSlice h) :=
  𝒜.regZeroSetOverlapInclusion h ≫ ofHom (𝒜.regZeroSetSliceInclusion h)

theorem regZeroSetOverlapSliceMap_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceMap h =
      𝒜.regZeroSetOverlapInclusion h ≫ ofHom (𝒜.regZeroSetSliceInclusion h) :=
  (rfl)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The map `regZeroSetOverlapSliceMap h` keeps each point: as a point of `X_J^reg`, the image of
`x ∈ L` is the point of `Z_J` underlying `x`. -/
theorem coe_regZeroSetOverlapSliceMap_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapSliceMap h x : 𝒜.regLocus J) = x.val := by
  rw [regZeroSetOverlapSliceMap_def, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    coe_regZeroSetSliceInclusion_apply, coe_regZeroSetOverlapInclusion_apply]

/-- The map `regZeroSetOverlapSliceMap h : L → regLocusSlice h` intertwines the actions of `Γ_J`
on both, restricted from its actions on `Z_J` and on `X_J^reg`. -/
theorem regZeroSetOverlapSliceMap_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapSliceMap h
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h) g (𝒜.regZeroSetOverlapSliceMap h x) := by
  rw [regZeroSetOverlapSliceMap_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    regZeroSetOverlapInclusion_restrictAction, ofHom_regZeroSetSliceInclusion_restrictAction]

/-- **The square of `c` and the slice footprint**, for `I ⊆ J`: the map
`c = regZeroSetOverlapSliceMap h : L → regLocusSlice h` followed by the footprint map
`ψ_C : regLocusSlice h → X_I^reg` is the footprint map `p = regZeroSetOverlapHom h : L → P`
followed by the inclusions `P → Z_I → X_I^reg`. -/
theorem regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceMap h ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      𝒜.regZeroSetOverlapHom h ≫ ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) := by
  rw [regZeroSetOverlapSliceMap_def, Category.assoc, ← ofHom_regZeroSetSliceFootprint_comp,
    ← Category.assoc, regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint,
    Category.assoc]

variable (k : Type w) [CommRing k]

/-- **The sheaf `𝓞_IJ` on the zeros above `V_I ∩ V_J`**, for `I ⊆ J`. With `L` the preimage of
`footprintInter J I` in `Z_J`, `c = regZeroSetOverlapSliceMap h : L → Y_IJ` its inclusion in the
slice `Y_IJ = regLocusSlice h` and `E_I = ∏_(α ∈ I) E_α`, this is the sheaf
`Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` of `k`-modules on `L`, where `o_(Y_IJ)` is the orientation sheaf
of `Y_IJ` for its charts as the slice of the normal coordinate `s_(J∖I)`
(`isNormalCoordinate_regLocusSlice`). -/
-- Reducible: it only names the sheaf in statements, and `rw` and `simp` must still see it as a
-- `sheafCompose` of an internal hom of a pullback, as for `regZeroSetTwistedOrientationSheaf`.
noncomputable abbrev regZeroSetOverlapSliceOrientationSheaf {I J : Finset A} (h : I ⊆ J) :
    (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))).Sheaf (ModuleCat.{w} k) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
    ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
      (orientationSheaf k (𝒜.regLocusSlice h) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))

theorem regZeroSetOverlapSliceOrientationSheaf_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceOrientationSheaf k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
          (orientationSheaf k (𝒜.regLocusSlice h)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) :=
  (rfl)

/-- **The `Γ_J`-equivariant sheaf `𝓞_IJ` on the zeros above `V_I ∩ V_J`**, for `I ⊆ J`: the
pullback along `c = regZeroSetOverlapSliceMap h` (equivariant by
`regZeroSetOverlapSliceMap_restrictAction`) of the equivariant structure
`SymplecticGeometry.orientationSheafEquivariantStructure` of the orientation sheaf of the slice
`Y_IJ = regLocusSlice h`, for the action of `Γ_J` on `Y_IJ` restricted from `X_J^reg`, twisted by
the orientation line `k ⊗ o(E_I)` on which `Γ_J` acts through the restriction `Γ_J → Γ_I`. Its
sheaf is `regZeroSetOverlapSliceOrientationSheaf k h`. -/
noncomputable def regZeroSetOverlapSliceOrientationEquivariantStructure {I J : Finset A}
    (h : I ⊆ J) :
    EquivariantStructure
      (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
        (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
          (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
          (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)))
      (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h))).pullback
      (𝒜.regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap_restrictAction h)).twist
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h))

theorem regZeroSetOverlapSliceOrientationEquivariantStructure_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      ((orientationSheafEquivariantStructure k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
            (𝒜.mapsTo_regLocusAct_regLocusSlice h))).pullback
          (𝒜.regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap_restrictAction h)).twist
        (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h)) :=
  (rfl)

/-- **The isomorphism from `𝓞_IJ`**, for `I ⊆ J`. With `L`, `P`, `c = regZeroSetOverlapSliceMap h`
and `p = regZeroSetOverlapHom h : L → P` as in the module docstring, `ι : P → Z_I` the inclusion,
`ψ_C = regLocusSliceFootprint h : Y_IJ → X_I^reg` and `𝓕_I = regZeroSetOrientationSheaf k I`, this
is the isomorphism from `𝓞_IJ = Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` to
`p^* ι^* Hom(k ⊗ o(E_I), 𝓕_I)`, the target of `regZeroSetOverlapOrientationIso h`. It is the
composite (`regZeroSetOverlapSliceOrientationIso_def`) of

* inside the twist by `k ⊗ o(E_I)`: the pullback along `c` of the inverse of
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local homeomorphism
  `ψ_C` (`isLocalHomeomorph_regLocusSliceFootprint`), then `TopCat.Sheaf.pullbackCompIsoOfComm`
  for the square `regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint`, then the pullback
  along `p` of `TopCat.Sheaf.pullbackCompIsoOfEq` splitting the pullback along `P → Z_I → X_I^reg`;
* the twist moved past the pullback along `p` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* the pullback along `p` of the twist moved past the pullback along `ι`. -/
noncomputable def regZeroSetOverlapSliceOrientationIso {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceOrientationSheaf k h ≅
      (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
            (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).symm ≪≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)).app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).mapIso
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app _)) ≪≫
    (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (𝒜.regZeroSetOverlapHom h)).symm.app _ ≪≫
    (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).mapIso
      ((Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
        (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).symm.app (𝒜.regZeroSetOrientationSheaf k I))

theorem regZeroSetOverlapSliceOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceOrientationIso k h =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
              (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
                (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).symm ≪≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
              (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)).app _ ≪≫
            (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).mapIso
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).symm.app _)) ≪≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (𝒜.regZeroSetOverlapHom h)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).mapIso
          ((Sheaf.pullbackSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
            (ofHom (ContinuousMap.subtypeVal
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                Set (𝒜.regZeroSet I))))).symm.app (𝒜.regZeroSetOrientationSheaf k I)) :=
  (rfl)

/-- The forward map of `regZeroSetOverlapSliceOrientationIso`, as the composite of the forward
maps of the steps of `regZeroSetOverlapSliceOrientationIso_def`. -/
theorem regZeroSetOverlapSliceOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
              (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
                (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv ≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
              (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)).hom.app _ ≫
            (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app _)) ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (𝒜.regZeroSetOverlapHom h)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)).map
          ((Sheaf.pullbackSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
            (ofHom (ContinuousMap.subtypeVal
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                Set (𝒜.regZeroSet I))))).inv.app (𝒜.regZeroSetOrientationSheaf k I)) := by
  rw [regZeroSetOverlapSliceOrientationIso_def]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
  -- `rfl`: the last factor is a `mapIso` between sheaves on `P` whose category is written through
  -- `TopCat.of` of the carrier of `P` on one side only, so `Functor.mapIso_hom` does not match it
  rfl

/-- **The isomorphism from `𝓞_IJ` is `Γ_J`-equivariant**, for `I ⊆ J`: the isomorphism
`regZeroSetOverlapSliceOrientationIso` intertwines the action of `Γ_J` on `𝓞_IJ`
(`regZeroSetOverlapSliceOrientationEquivariantStructure`) with its action on the pullback along
`p = regZeroSetOverlapHom h` of the restriction to `P` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure`, on which `Γ_J` acts through the restriction
`Γ_J → Γ_I`. This target is that of `isHom_regZeroSetOverlapOrientationIso_hom`. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed. -/
theorem isHom_regZeroSetOverlapSliceOrientationIso_hom {I J : Finset A} (h : I ⊆ J) :
    EquivariantStructure.IsHom (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
      ((((𝒜.regZeroSetOrientationEquivariantStructure k I).restrict _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))).comap
          (Finset.restrict₂MonoidHom Γ h)).pullback
        (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h))
      (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have hc := 𝒜.regZeroSetOverlapSliceMap_restrictAction h
  have hp := 𝒜.regZeroSetOverlapHom_restrictAction h
  have hψC := 𝒜.regLocusSliceFootprint_restrictAction h
  have hP := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regZeroSet I))
    (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
      (𝒜.mapsTo_regLocusAct_regZeroSet I)) _
    (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
      (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))
  have hzI := ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
    (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)
  -- inside the twist: the inverse of the isomorphism along `ψ_C`, pulled back along `c`
  have hL := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) _ (𝒜.regLocusAct I)
    (Finset.restrict₂MonoidHom Γ h) (𝒜.regLocusSliceFootprint h)
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h) hψC
  have h1 := (EquivariantStructure.IsHom.inv hL).pullback _ hc
  -- the square `c ≫ ψ_C = p ≫ (P → Z_I → X_I^reg)`
  have h2 := EquivariantStructure.IsHom.pullbackCompIsoOfComm_hom_app
    (e'' := orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I))
    (πf := MonoidHom.id _) (πg := Finset.restrict₂MonoidHom Γ h)
    (πf' := Finset.restrict₂MonoidHom Γ h) (πg' := MonoidHom.id _) hc hψC hp
    (TopCat.comp_apply_eq_of_semiconj_of_semiconj (MonoidHom.id _) (MonoidHom.id _) _ _ hP hzI)
    (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h)
    (by rw [MonoidHom.comp_id, MonoidHom.id_comp])
  simp only [EquivariantStructure.comap_id] at h2
  -- the pullback along `p` of the splitting of the pullback along `P → Z_I → X_I^reg`
  have h3 := ((EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq
    (e'' := orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I))
    (π := MonoidHom.id _) (π' := MonoidHom.id _) hP hzI
    (TopCat.comp_apply_eq_of_semiconj_of_semiconj (MonoidHom.id _) (MonoidHom.id _) _ _ hP hzI)
    rfl).comap (Finset.restrict₂MonoidHom Γ h)).pullback _ hp
  simp only [MonoidHom.comp_id, EquivariantStructure.comap_id] at h3
  have hA := (h1.comp (h2.comp h3)).twist
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h))
  -- the moves of the twist past the pullbacks along `p` and along `P → Z_I`
  have h4 := EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist
    ((((orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I)).pullback _
        hzI).pullback _ hP).comap (Finset.restrict₂MonoidHom Γ h))
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h)) hp
  rw [← EquivariantStructure.comap_twist] at h4
  have h5 := ((EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist
    ((orientationSheafEquivariantStructure k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusAct I)).pullback _ hzI)
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k) hP).comap
      (Finset.restrict₂MonoidHom Γ h)).pullback _ hp
  rw [regZeroSetOverlapSliceOrientationIso_hom,
    regZeroSetOverlapSliceOrientationEquivariantStructure_def, EquivariantStructure.restrict_def,
    regZeroSetOrientationEquivariantStructure_def, regLocusOrientationSheafEquivariantStructure_def,
    EquivariantStructure.restrict_def]
  exact hA.comp (h4.comp h5)

end TauCeti.ImplicitAtlasWithBoundary

end
