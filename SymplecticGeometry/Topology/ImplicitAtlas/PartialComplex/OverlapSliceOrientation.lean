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
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Restrict.PushforwardOfLE
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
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
* `stalkPullbackIso_inv_stalkFunctor_map_regZeroSetOverlapSliceOrientationIso_hom_apply`:
  the isomorphism on stalks. At a point `z` of `L`, with germs read as linear maps on
  `k ⊗ o(E_I)` through `TopCat.Presheaf.stalkCompIso` and Tau Ceti's
  `TopCat.Sheaf.stalkPullbackIso`, it is the stalk map at `c z` of the inverse of
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ_C`, followed by the
  identification of the stalks of `o_(X_I^reg)` at the equal points `ψ_C (c z)` and the image of
  `p z` in `X_I^reg`. The proof follows
  `stalkPullbackIso_hom_comp_stalkFunctor_map_regZeroSetOverlapOrientationIso_hom` and
  `stalkPullbackIso_inv_stalkFunctor_map_regZeroSetSliceOrientationIso_hom_apply` (all three in
  `TauCeti.ImplicitAtlasWithBoundary`).
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapFootprint h`: the footprint map from `L` to
  the open `W = V_I ⊓ V_J` of `X` (`footprintOpens I ⊓ footprintOpens J`), which is
  `Γ_J`-invariant (`regZeroSetOverlapFootprint_restrictAction`). It goes through the open
  `U_I = footprintInter I J` of `V_I` and the map `footprintInterToInf I J : U_I → W` that keeps
  each point of `X`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceVirtualOrientationIso k h`: the
  isomorphism on `W` from the sheaf of `Γ_J`-invariant sections of the pushforward of `𝓞_IJ` along
  that footprint map to the restriction to `W` of the virtual orientation sheaf
  `virtualOrientationSheaf 𝒜 k`. It applies `regZeroSetOverlapSliceOrientationIso k h`, passes to
  the quotient by the kernel of `Γ_J → Γ_I` as `chartOrientationSheafOverlapIso` does, reaches the
  restriction of `chartOrientationSheaf 𝒜 k I`, and ends with the inverse of
  `virtualOrientationSheafFootprintIso 𝒜 k I W`. Its inverse on sections is
  `coe_invariantPushforwardObjEquiv_regZeroSetOverlapSliceVirtualOrientationIso_inv_app_apply`.
  To read a sheaf on `U_I` on `W`, it uses
  `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoOfLE`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space), 4.1.3
  (the virtual orientation sheaf) and A.6.2 (the orientation sheaf of a manifold), and Section 4.3
  (the local computation of the partial virtual complexes, whose invariant sections this sheaf
  receives), as context.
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

/-- **The isomorphism from `𝓞_IJ`, on stalks**, for `I ⊆ J`. Let `z` be a point of `L`, and keep
the notation of `regZeroSetOverlapSliceOrientationIso`, with `j : Z_I → X_I^reg` the inclusion.
Read a germ `t` at `z` of `𝓞_IJ = Hom(k ⊗ o(E_I), c^* o_(Y_IJ))` as a linear map from
`k ⊗ o(E_I)` to the stalk of `c^* o_(Y_IJ)` at `z`, through `TopCat.Presheaf.stalkCompIso`, and
read the image of `t` under the stalk map at `z` of `regZeroSetOverlapSliceOrientationIso` as a
linear map from `k ⊗ o(E_I)` to the stalk of `𝓕_I` at `ι (p z)`, through the inverses of
Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` along `p` and `ι` and through `stalkCompIso`.

Then the value of the second at `l ∈ k ⊗ o(E_I)`, taken to the stalk of `o_(X_I^reg)` at
`j (ι (p z))` by the inverse of `stalkPullbackIso` along `j`, is the value of the first at `l`,
taken to the stalk of `o_(Y_IJ)` at `c z` by the inverse of `stalkPullbackIso` along `c`, then
mapped by the stalk map at `c z` of the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ_C`, and taken to the
stalk of `o_(X_I^reg)` at `ψ_C (c z)` by the inverse of `stalkPullbackIso` along `ψ_C`, followed
by the identification of the stalks at the equal points `ψ_C (c z)` and `j (ι (p z))`
(`regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint`). In words: the moves of the twist
past the pullbacks along `p` and `ι`, and the identifications of iterated pullbacks, disappear on
stalks, and only the comparison along `ψ_C` is left. -/
theorem stalkPullbackIso_inv_stalkFunctor_map_regZeroSetOverlapSliceOrientationIso_hom_apply
    {I J : Finset A} (h : I ⊆ J)
    (z : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)))
    (t : ↑(Presheaf.stalk (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).presheaf z))
    (l : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
        (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))) (𝒜.regZeroSetOverlapHom h z))).inv
      (((Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))) (𝒜.regZeroSetOverlapHom h z))
          (𝒜.regZeroSetOrientationSheaf k I).presheaf).hom
        ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))))
            (𝒜.regZeroSetTwistedOrientationSheaf k I) (𝒜.regZeroSetOverlapHom h z)).inv
          ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)
            ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
              ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
                Set (𝒜.regZeroSet I))))).obj
              (𝒜.regZeroSetTwistedOrientationSheaf k I)) z).inv
            ((Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
              (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom.hom t)))).hom l) =
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
          (ConcreteCategory.congr_hom
            (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h) z))
        ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))
            (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
            (𝒜.regZeroSetOverlapSliceMap h z)).inv
          ((Presheaf.stalkFunctor (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h z)).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
              (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv.hom
            ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)
                (orientationSheaf k (𝒜.regLocusSlice h)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) z).inv
              (((Presheaf.stalkCompIso
                  (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) z
                  ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
                    (orientationSheaf k (𝒜.regLocusSlice h)
                      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).presheaf).hom
                t).hom l)))) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  -- the claim, as an equality of morphisms into `Hom(k ⊗ o(E_I), -)` of stalks
  have key : (Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (𝒜.regZeroSetOverlapSliceOrientationIso k h).hom.hom ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapHom h)
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))).obj
          (𝒜.regZeroSetTwistedOrientationSheaf k I)) z).inv ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
            Set (𝒜.regZeroSet I))))
          (𝒜.regZeroSetTwistedOrientationSheaf k I) (𝒜.regZeroSetOverlapHom h z)).inv ≫
      (Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))) (𝒜.regZeroSetOverlapHom h z))
          (𝒜.regZeroSetOrientationSheaf k I).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
          (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
              Set (𝒜.regZeroSet I))) (𝒜.regZeroSetOverlapHom h z))).inv =
      (Presheaf.stalkCompIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) z
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
            (orientationSheaf k (𝒜.regLocusSlice h)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)
            (orientationSheaf k (𝒜.regLocusSlice h)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) z).inv ≫
          (Presheaf.stalkFunctor (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h z)).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
              (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv.hom ≫
          (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))
            (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
            (𝒜.regZeroSetOverlapSliceMap h z)).inv ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
            (ConcreteCategory.congr_hom
              (𝒜.regZeroSetOverlapSliceMap_comp_ofHom_regLocusSliceFootprint h) z))) := by
    rw [regZeroSetOverlapSliceOrientationIso_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
    -- `erw` here and below: the sheaves of the steps agree with those of the lemmas only up to
    -- unfolding `Functor.comp_obj`, `sheafCompose_obj_obj` and `regZeroSetOrientationSheaf`.
    -- The moves of the twist past the pullbacks along `ι` and `p` drop out on stalks.
    erw [Sheaf.stalkPullbackIso_inv_naturality_assoc,
      Sheaf.stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc,
      Sheaf.stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv_assoc]
    -- the steps inside the twist, read through `stalkCompIso`
    erw [Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc,
      Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc,
      Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc]
    refine congrArg (_ ≫ ·) ?_
    -- both sides as `Hom(k ⊗ o(E_I), -)` of one morphism of stalks
    erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    erw [← Functor.map_comp (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))),
      ← Functor.map_comp (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))),
      ← Functor.map_comp (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))]
    refine congrArg _ ?_
    -- the comparison along `ψ_C`, pulled back along `c`, read through `stalkPullbackIso`
    rw [← cancel_epi (Sheaf.stalkPullbackIso _ (𝒜.regZeroSetOverlapSliceMap h) _ z).hom,
      Iso.hom_inv_id_assoc]
    erw [← Sheaf.stalkPullbackIso_hom_naturality_assoc]
    refine congrArg (_ ≫ ·) ?_
    -- the identifications of iterated pullbacks become those of stalks at equal points
    rw [← cancel_epi (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regLocusSliceFootprint h)) _ _).hom,
      Iso.hom_inv_id_assoc]
    erw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app_assoc]
    erw [← Sheaf.stalkPullbackIso_hom_naturality_assoc, Iso.hom_inv_id_assoc]
    erw [
      Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
    erw [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- evaluate at `t` and then at `l`
  have := congrArg (fun f ↦ (ConcreteCategory.hom f t).hom l) key
  simp only [ConcreteCategory.comp_apply] at this
  -- `erw`: the left side of `ModuleCat.ihom_map_hom_apply` matches the terms here only up to
  -- unfolding `ConcreteCategory.hom` on `ModuleCat`
  erw [ModuleCat.ihom_map_hom_apply, ModuleCat.ihom_map_hom_apply] at this
  exact this

/-! ### The orientation sheaf of the slice as the virtual orientation sheaf on `V_I ∩ V_J`

Write `W = V_I ⊓ V_J` for the open `footprintOpens I ⊓ footprintOpens J` of `X`. It is the open
`U_I = footprintInter I J` of `V_I`, seen in `X`, through `footprintInterToInf I J : U_I → W`, which
keeps each point of `X`. -/

/-- For finite `I`, `J`, the map from the open `U_I = footprintInter I J` of `V_I` to the open
`V_I ⊓ V_J` of `X` that keeps each point of `X`. It is a homeomorphism; it is used to read
sheaves on `U_I` as sheaves on the open `V_I ⊓ V_J` of `X`. -/
def footprintInterToInf (I J : Finset A) :
    TopCat.of (𝒜.footprintInter I J) ⟶
      TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :=
  ofHom ⟨fun x ↦ ⟨x.val.val, x.val.property, 𝒜.mem_footprintInter.1 x.property⟩, by fun_prop⟩

/-- The map `footprintInterToInf I J` keeps each point of `X`. -/
theorem coe_footprintInterToInf_apply (I J : Finset A) (x : TopCat.of (𝒜.footprintInter I J)) :
    (𝒜.footprintInterToInf I J x : X) = (x.val : X) :=
  (rfl)

/-- The preimage of `V_I ⊓ V_J` under the inclusion `V_I → X` lies in `U_I = footprintInter I J`
(the two are equal). -/
theorem map_obj_inf_le_footprintInter (I J : Finset A) :
    (Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)) ≤
      𝒜.footprintInter I J :=
  fun _ hx ↦ 𝒜.mem_footprintInter.2 hx.2

/-- For `I ⊆ J`, the footprint map from the preimage `L` of `U_J = footprintInter J I` in `Z_J` to
the open `V_I ⊓ V_J` of `X`: the footprint map `p = regZeroSetOverlapHom h : L → P`, followed by
the footprint map `P → U_I` and by `footprintInterToInf I J`. It sends a point of `L` to its
footprint in `X` (`coe_regZeroSetOverlapFootprint_apply`). -/
noncomputable def regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :=
  𝒜.regZeroSetOverlapHom h ≫
    (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) ≫
    𝒜.footprintInterToInf I J

theorem regZeroSetOverlapFootprint_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapFootprint h =
      𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) ≫
        𝒜.footprintInterToInf I J :=
  (rfl)

/-- The map `regZeroSetOverlapFootprint h` sends a point of `L` to its footprint in `X`. -/
theorem coe_regZeroSetOverlapFootprint_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapFootprint h x : X) = (𝒜.regZeroSetFootprint J x.val : X) := by
  have hx := ConcreteCategory.congr_hom (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
  rw [regZeroSetOverlapFootprint_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    coe_footprintInterToInf_apply, hx, coe_footprintInterIso_hom_apply]
  exact congrArg Subtype.val (Opens.coe_ofHomRestrictPreimage_apply _ _ _)

/-- The map `regZeroSetOverlapFootprint h` is invariant under the action of `Γ_J` on `L`. -/
theorem regZeroSetOverlapFootprint_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapFootprint h
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)) g x) =
      𝒜.regZeroSetOverlapFootprint h x := by
  rw [regZeroSetOverlapFootprint_def]
  exact comp_apply_eq_of_apply_eq
    (comp_apply_eq_of_semiconj_of_apply_eq (Finset.restrict₂MonoidHom Γ h)
      (𝒜.regZeroSetOverlapHom_restrictAction h)
      (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _))
    (𝒜.footprintInterToInf I J) g x

/-- **The orientation sheaf of `Y_IJ` as the virtual orientation sheaf on `V_I ∩ V_J`**, for
`I ⊆ J`. With `W = V_I ⊓ V_J` the open `footprintOpens I ⊓ footprintOpens J` of `X`, `L` the
preimage of `footprintInter J I` in `Z_J` and `φ = regZeroSetOverlapFootprint h : L → W` the
footprint map, this is the isomorphism from the sheaf on `W` of `Γ_J`-invariant sections of the
pushforward along `φ` of `𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` to the restriction to
`W` of the virtual orientation sheaf. It is the composite
(`regZeroSetOverlapSliceVirtualOrientationIso_def`) of

* the inverse of `SymplecticGeometry.EquivariantStructure.invariantPushforwardPushforwardIso`,
  which writes `φ` as the footprint map `L → U_I` followed by `footprintInterToInf I J`;
* pushed forward along `footprintInterToInf I J`: the map of invariant pushforwards induced by the
  `Γ_J`-equivariant isomorphism `regZeroSetOverlapSliceOrientationIso k h`, the inverse of the
  passage to the quotient by the kernel of `Γ_J → Γ_I`
  (`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`, as in
  `chartOrientationSheafOverlapIso`), and the inverse of
  `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`, which reach the
  restriction of `chartOrientationSheaf 𝒜 k I` to `U_I`;
* the identification `TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoOfLE` of its
  pushforward along `footprintInterToInf I J` with the restriction to `W` of its pushforward to
  `X`;
* the inverse of `virtualOrientationSheafFootprintIso 𝒜 k I W`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used. -/
noncomputable def regZeroSetOverlapSliceVirtualOrientationIso {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforward
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h) ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationSheaf k) :=
  ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforwardPushforwardIso
      _ (comp_apply_eq_of_semiconj_of_apply_eq (Finset.restrict₂MonoidHom Γ h)
        (𝒜.regZeroSetOverlapHom_restrictAction h)
        (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _))
      (by rw [Category.assoc, regZeroSetOverlapFootprint_def])).symm ≪≫
    (Sheaf.pushforward _ (𝒜.footprintInterToInf I J)).mapIso
      (EquivariantStructure.invariantPushforwardMapIso _ _
          (𝒜.regZeroSetOverlapSliceOrientationIso k h)
          (𝒜.isHom_regZeroSetOverlapSliceOrientationIso_hom k h) ≪≫
        (EquivariantStructure.invariantPushforwardPullbackCompIso _ (Finset.restrict₂MonoidHom Γ h)
          (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
          (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
          (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
          (𝒜.surjective_regZeroSetOverlapHom h)
          (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h)).symm ≪≫
        ((𝒜.regZeroSetOrientationEquivariantStructure k I).sheafRestrictInvariantPushforwardIso
          _ _ _).symm ≪≫
        (𝒜.footprintInter I J).sheafRestrict.mapIso
          (eqToIso (𝒜.chartOrientationSheaf_def k I).symm)) ≪≫
    ((Opens.pushforwardCompSheafRestrictIsoOfLE _ _ (𝒜.map_obj_inf_le_footprintInter I J)
      (𝒜.footprintInterToInf I J) (𝒜.coe_footprintInterToInf_apply I J) _).app
        (𝒜.chartOrientationSheaf k I)).symm ≪≫
    (𝒜.virtualOrientationSheafFootprintIso k I _
      (inf_le_left : (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)) ≤ _)).symm

theorem regZeroSetOverlapSliceVirtualOrientationIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h =
      (EquivariantStructure.invariantPushforwardPushforwardIso
          (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
          _ (comp_apply_eq_of_semiconj_of_apply_eq (Finset.restrict₂MonoidHom Γ h)
            (𝒜.regZeroSetOverlapHom_restrictAction h)
            (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _))
          (by rw [Category.assoc, regZeroSetOverlapFootprint_def])).symm ≪≫
        (Sheaf.pushforward _ (𝒜.footprintInterToInf I J)).mapIso
          (EquivariantStructure.invariantPushforwardMapIso _ _
              (𝒜.regZeroSetOverlapSliceOrientationIso k h)
              (𝒜.isHom_regZeroSetOverlapSliceOrientationIso_hom k h) ≪≫
            (EquivariantStructure.invariantPushforwardPullbackCompIso _
              (Finset.restrict₂MonoidHom Γ h)
              (𝒜.regZeroSetOverlapHom h) (𝒜.regZeroSetOverlapHom_restrictAction h) _
              (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
              (Finset.surjective_restrict₂MonoidHom Γ h) (𝒜.isOpenMap_regZeroSetOverlapHom h)
              (𝒜.surjective_regZeroSetOverlapHom h)
              (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapHom_eq h)).symm ≪≫
            ((𝒜.regZeroSetOrientationEquivariantStructure k I).sheafRestrictInvariantPushforwardIso
              _ _ _).symm ≪≫
            (𝒜.footprintInter I J).sheafRestrict.mapIso
              (eqToIso (𝒜.chartOrientationSheaf_def k I).symm)) ≪≫
        ((Opens.pushforwardCompSheafRestrictIsoOfLE _ _ (𝒜.map_obj_inf_le_footprintInter I J)
          (𝒜.footprintInterToInf I J) (𝒜.coe_footprintInterToInf_apply I J) _).app
            (𝒜.chartOrientationSheaf k I)).symm ≪≫
        (𝒜.virtualOrientationSheafFootprintIso k I _
          (inf_le_left : (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)) ≤
            _)).symm :=
  (rfl)

/-- **The inverse of `regZeroSetOverlapSliceVirtualOrientationIso` on sections.** Let `V` be an
open of `W = V_I ⊓ V_J` and `t` a section of the virtual orientation sheaf over `V`. Read through
`invariantPushforwardObjEquiv`, the inverse sends `t` to the section of `𝓞_IJ` over the preimage of
`V` in `L` obtained as follows: project `t` to the chart at `I` (`virtualOrientationSheafπ`), read
the result as a section of `chartOrientationSheaf 𝒜 k I` over the open of `U_I` over `V`
(`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoOfLE`), and then as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over its preimage in `P`
(`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`); pull that back
along `p = regZeroSetOverlapHom h` (the unit `F ⟶ p_* p^* F`), apply the inverse of
`regZeroSetOverlapSliceOrientationIso k h`, and restrict along the equality of the two
descriptions of the preimage of `V` in `L`. -/
theorem coe_invariantPushforwardObjEquiv_regZeroSetOverlapSliceVirtualOrientationIso_inv_app_apply
    {I J : Finset A} (h : I ⊆ J)
    (V : Opens (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (t : ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationSheaf k)).obj.obj (op V)) :
    ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforwardObjEquiv
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h) V
        ((𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).inv.hom.app (op V) t) :
        (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).obj.obj
          (op ((Opens.map (𝒜.regZeroSetOverlapFootprint h)).obj V))) =
      (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).obj.map
        (eqToHom (by
          rw [regZeroSetOverlapFootprint_def, Opens.map_comp_obj, Opens.map_comp_obj]; rfl))
        ((𝒜.regZeroSetOverlapSliceOrientationIso k h).inv.hom.app _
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
              ((Opens.map (𝒜.footprintInterToInf I J)).obj V)
              (((𝒜.regZeroSetOrientationEquivariantStructure k
                  I).sheafRestrictInvariantPushforwardIso (ofHom (𝒜.regZeroSetFootprint I))
                  (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J)).hom.hom.app
                  (op ((Opens.map (𝒜.footprintInterToInf I J)).obj V))
                (((𝒜.footprintInter I J).sheafRestrict.map
                  (eqToHom (𝒜.chartOrientationSheaf_def k I))).hom.app
                    (op ((Opens.map (𝒜.footprintInterToInf I J)).obj V))
                  ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterToInf I J)
                      ((𝒜.footprintInter I J).sheafRestrict.obj (𝒜.chartOrientationSheaf k I))
                      V).hom
                    (((Opens.pushforwardCompSheafRestrictIsoOfLE _ _
                        (𝒜.map_obj_inf_le_footprintInter I J) (𝒜.footprintInterToInf I J)
                        (𝒜.coe_footprintInterToInf_apply I J) _).hom.app
                        (𝒜.chartOrientationSheaf k I)).hom.app (op V)
                      (((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
                          Opens (TopCat.of X)).sheafRestrict.map
                        (𝒜.virtualOrientationSheafπ k I)).hom.app (op V) t)))))).val)) := by
  rw [regZeroSetOverlapSliceVirtualOrientationIso_def]
  simp only [Iso.trans_inv, Iso.symm_inv, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.mapIso_inv, Iso.app_hom]
  have hp := comp_apply_eq_of_semiconj_of_apply_eq (Finset.restrict₂MonoidHom Γ h)
    (𝒜.regZeroSetOverlapHom_restrictAction h)
    (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _)
  have H := fun (s : ((Sheaf.pushforward (ModuleCat.{w} k) (𝒜.footprintInterToInf I J)).obj
      ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforward _
        hp)).obj.obj (op V)) ↦
    (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k
      h).coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply
      (f := 𝒜.footprintInterToInf I J) (q := 𝒜.regZeroSetOverlapFootprint h) _ hp
      (by rw [Category.assoc, regZeroSetOverlapFootprint_def]) V
      ((Sheaf.pushforwardObjObjIso (𝒜.footprintInterToInf I J)
        ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforward _
          hp) V).hom s)
  simp only [Iso.hom_inv_id_apply] at H
  rw [H]
  rw [← ConcreteCategory.comp_apply _ (Sheaf.pushforwardObjObjIso _ _ _).hom,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  open EquivariantStructure in
  rw [invariantPushforwardMapIso_inv,
    coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply,
    coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply]
  rw [eqToIso.inv]
  -- `erw`: the restriction of the projection is written with the instances of `Opens.sheafRestrict`
  -- on one side only
  erw [virtualOrientationSheafFootprintIso_hom]
  -- `rfl`: the two sides index the sections of `𝓞_IJ` by the preimage of `V` under `p ≫ q_I` and
  -- by the preimage under `p` of its preimage under `q_I`, which are equal by `Opens.map_comp_obj`
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
