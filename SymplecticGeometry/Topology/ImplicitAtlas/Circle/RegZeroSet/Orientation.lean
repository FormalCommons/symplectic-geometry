/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationPullback

/-!
# The circle acting on the orientation sheaves of the regular zero sets

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary, and `z : Circle`. The homeomorphisms by which `z` acts on the regular loci `X_I^reg`,
on the regular zero sets `Z_I` and on the slices
(`SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic`) are local homeomorphisms
between regular loci of the same atlas, so the comparisons of orientation sheaves along local
homeomorphisms of `SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback`, with
both atlases `𝒜`, apply to them. This file gives their cases for the action of `z`, each with
its equivariance for `Γ_I`:

* `SymplecticGeometry.CircleEquivariantAtlas.regLocusOrientationIso`: the pullback along `z` of
  the orientation sheaf of `X_I^reg` is that sheaf (`regLocusOrientationPullbackIso`);
* `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetOrientationIso`: the same for its
  restriction `regZeroSetOrientationSheaf` to `Z_I` (`regZeroSetOrientationPullbackIso`);
* `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetTwistedOrientationIso`: the same for the
  twisted sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I` (`regZeroSetTwistedOrientationPullbackIso`).

It then proves that these comparisons commute with the slice isomorphisms, for `I ⊆ J`:

* `pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso`, on the
  slices of the regular loci, the case of `TauCeti.ImplicitAtlasWithBoundary`
  `.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso`;
* `pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`, on the
  parts `W_IJ` of the regular zero sets, the case of `TauCeti.ImplicitAtlasWithBoundary`
  `.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationPullbackIso`;
* `pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`, for the
  twisted sheaves and `regZeroSetSliceOrientationIso`, the case of
  `TauCeti.ImplicitAtlasWithBoundary`
  `.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso`.
  It has the form of the field
  `pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso` of
  `TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData`.

The file follows `SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation`,
`SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Shrinking` and
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.SliceOrientation`, which do the
same for the open embeddings of a shrinking.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the sheaves
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero sets and their compatibility with the footprint
  maps `ψ_IJ`) and Definition 8.2.1 (the equivariant atlases).
-/

public section

noncomputable section

open CategoryTheory TopCat TauCeti TauCeti.ImplicitAtlasWithBoundary
open scoped TensorProduct

universe w

namespace SymplecticGeometry.CircleEquivariantAtlas

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜) (k : Type w)

section Ring

variable [Ring k]

/-- **The circle on the orientation sheaves of the regular loci.** The pullback, along the
action of `z` on `X_I^reg`, of the orientation sheaf of `X_I^reg` is isomorphic to that sheaf,
for the charts `regLocusChartedSpace`: the case of `regLocusOrientationPullbackIso` for the
homeomorphism `regLocusCircleAct I z`. -/
def regLocusOrientationIso (I : Finset A) (z : Circle) :
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒮.regLocusCircleAct I z).toContinuousMap)).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) :=
  𝒜.regLocusOrientationPullbackIso 𝒜 k rfl (𝒮.regLocusCircleAct I z).isLocalHomeomorph

theorem regLocusOrientationIso_def (I : Finset A) (z : Circle) :
    𝒮.regLocusOrientationIso k I z =
      𝒜.regLocusOrientationPullbackIso 𝒜 k rfl (𝒮.regLocusCircleAct I z).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci is equivariant**: from the
pullback along the action of `z` of `regLocusOrientationSheafEquivariantStructure` at `I` to
that structure itself. -/
theorem isHom_regLocusOrientationIso_hom (I : Finset A) (z : Circle) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback
        (ofHom (𝒮.regLocusCircleAct I z).toContinuousMap)
        (fun g x ↦ 𝒮.regLocusCircleAct_regLocusAct I z g x))
      (𝒜.regLocusOrientationSheafEquivariantStructure k I)
      (𝒮.regLocusOrientationIso k I z).hom := by
  rw [regLocusOrientationIso_def]
  exact 𝒜.isHom_regLocusOrientationPullbackIso_hom 𝒜 k _ _
    (fun g x ↦ 𝒮.regLocusCircleAct_regLocusAct I z g x)

end Ring

section CommRing

variable [CommRing k]

/-- **The circle on the orientation sheaves of the regular zero sets.** The pullback, along the
action of `z` on `Z_I`, of the restriction `regZeroSetOrientationSheaf` to `Z_I` of the
orientation sheaf of `X_I^reg` is isomorphic to that sheaf: the case of
`regZeroSetOrientationPullbackIso` for the actions of `z` on `X_I^reg` and on `Z_I` and the square
`ofHom_subtypeVal_comp_regLocusCircleAct`. -/
def regZeroSetOrientationIso (I : Finset A) (z : Circle) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap)).obj
        (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜.regZeroSetOrientationSheaf k I :=
  𝒜.regZeroSetOrientationPullbackIso 𝒜 k rfl (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z)
    (𝒮.regLocusCircleAct I z).isLocalHomeomorph

theorem regZeroSetOrientationIso_def (I : Finset A) (z : Circle) :
    𝒮.regZeroSetOrientationIso k I z =
      𝒜.regZeroSetOrientationPullbackIso 𝒜 k rfl (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z)
        (𝒮.regLocusCircleAct I z).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: from
the pullback along the action of `z` on `Z_I` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` at `I` to that restriction itself. -/
theorem isHom_regZeroSetOrientationIso_hom (I : Finset A) (z : Circle) :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
          (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback
        (ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap)
        (fun g x ↦ 𝒮.regZeroSetCircleAct_restrictAction I z g x))
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
        (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I))
      (𝒮.regZeroSetOrientationIso k I z).hom := by
  rw [regZeroSetOrientationIso_def]
  exact 𝒜.isHom_regZeroSetOrientationPullbackIso_hom 𝒜 k _ _ _
    (fun g x ↦ 𝒮.regLocusCircleAct_regLocusAct I z g x)

/-- **The circle on the twisted orientation sheaves of the regular zero sets.** The pullback,
along the action of `z` on `Z_I`, of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I`, the twist of
`regZeroSetOrientationSheaf` by `k ⊗ o(E_I)`, is isomorphic to that sheaf: the case of
`regZeroSetTwistedOrientationPullbackIso` for the actions of `z` on `X_I^reg` and on `Z_I`. -/
def regZeroSetTwistedOrientationIso (I : Finset A) (z : Circle) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  𝒜.regZeroSetTwistedOrientationPullbackIso 𝒜 k rfl
    (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z) (𝒮.regLocusCircleAct I z).isLocalHomeomorph

theorem regZeroSetTwistedOrientationIso_def (I : Finset A) (z : Circle) :
    𝒮.regZeroSetTwistedOrientationIso k I z =
      𝒜.regZeroSetTwistedOrientationPullbackIso 𝒜 k rfl
        (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z)
        (𝒮.regLocusCircleAct I z).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: from the pullback along the action of `z` on `Z_I` of
`regZeroSetOrientationEquivariantStructure` at `I` to that structure itself. -/
theorem isHom_regZeroSetTwistedOrientationIso_hom (I : Finset A) (z : Circle) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback
        (ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap)
        (fun g x ↦ 𝒮.regZeroSetCircleAct_restrictAction I z g x))
      (𝒜.regZeroSetOrientationEquivariantStructure k I)
      (𝒮.regZeroSetTwistedOrientationIso k I z).hom := by
  rw [regZeroSetTwistedOrientationIso_def]
  exact 𝒜.isHom_regZeroSetTwistedOrientationPullbackIso_hom 𝒜 k _ _ _
    (fun g x ↦ 𝒮.regLocusCircleAct_regLocusAct I z g x)

/-! ### The slices -/

/-- **The slice comparison on the slices of the regular loci commutes with the circle.** For
finite `I ⊆ J` and `z : Circle`, let `C` be the slice of `X_J^reg` over `X_I^reg`, `g : C → C`
the action of `z` on it, `i` its inclusion, `ψ_C` its footprint map, and `φ_I`, `φ_J` the actions
of `z` on the regular loci. Write `R_I`, `R_J` for the comparisons `regLocusOrientationIso`. Two
morphisms from `g^* Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg))` to `ψ_C^* o_(X_I^reg)` agree:

* `g^*` of `regLocusSliceNormalOrientationIso`, then the identification
  `g^* ψ_C^* ≅ ψ_C^* φ_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  `ofHom_regLocusSliceCircleAct_comp_regLocusSliceFootprint`, then `ψ_C^*` of `R_I`;
* the twist moved past `g^*`, then the twist of the identification `g^* i^* ≅ i^* φ_J^*` of the
  pullbacks along the two factorizations of `C → X_J^reg`, followed by `i^*` of `R_J`; then
  `regLocusSliceNormalOrientationIso`. -/
theorem pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso
    {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒮.regLocusSliceCircleAct h z).toContinuousMap)).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒮.ofHom_regLocusSliceCircleAct_comp_regLocusSliceFootprint h z)).hom.app
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regLocusSliceFootprint h))).map
        (𝒮.regLocusOrientationIso k I z).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒮.regLocusSliceCircleAct h z).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
          (orientationSheaf k (𝒜.regLocus J)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (h := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) ≫
              ofHom (𝒮.regLocusCircleAct J z).toContinuousMap)
            (𝒮.ofHom_regLocusSliceCircleAct_comp_subtypeVal h z)).hom.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
            (g := ofHom (𝒮.regLocusCircleAct J z).toContinuousMap) rfl).inv.app
            (orientationSheaf k (𝒜.regLocus J)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).map
            (𝒮.regLocusOrientationIso k J z).hom) ≫
      (𝒜.regLocusSliceNormalOrientationIso k h).hom := by
  rw [regLocusOrientationIso_def, regLocusOrientationIso_def]
  exact 𝒜.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso
    𝒜 k h rfl rfl (φI := (𝒮.regLocusCircleAct I z).toContinuousMap)
    (𝒮.regLocusCircleAct I z).isLocalHomeomorph (φJ := (𝒮.regLocusCircleAct J z).toContinuousMap)
    (𝒮.regLocusCircleAct J z).isLocalHomeomorph (𝒮.kuranishiSdiff_regLocusCircleAct I J z)
    (𝒮.preimage_regLocusCircleAct_regLocusSlice h z).ge
    (𝒮.isLocalHomeomorph_inclusion_regLocusSlice h z)
    (𝒮.restrictPreimage_comp_inclusion_regLocusSlice h z)
    (𝒮.regLocusSliceFootprint_regLocusSliceCircleAct h z)

/-- **The slice comparison over the regular zeros commutes with the circle.** For finite `I ⊆ J`
and `z : Circle`, let `W` be the part of `Z_J` over `X_I^reg`, `g_W : W → W` the action of `z` on
it, `w` its inclusion in `Z_J` and `ψ` its footprint map. Write `𝓕_I` for the orientation sheaf
`regZeroSetOrientationSheaf` of `Z_I`, and `R_I : z^* 𝓕_I ≅ 𝓕_I`, `R_J` for the comparisons
`regZeroSetOrientationIso`. Two morphisms from `g_W^* Hom(k ⊗ o(E_(J∖I)), w^* 𝓕_J)` to
`ψ^* 𝓕_I` agree:

* `g_W^*` of `regZeroSetSliceNormalOrientationIso`, then the identification
  `g_W^* ψ^* ≅ ψ^* z^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  `ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint`, then `ψ^*` of `R_I`;
* the twist moved past `g_W^*`, then the twist of the identification `g_W^* w^* ≅ w^* z^*`
  for the square `ofHom_subtypeVal_comp_regZeroSetCircleAct`, followed by `w^*` of `R_J`; then
  `regZeroSetSliceNormalOrientationIso`.

It is the restriction to the regular zeros of
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso
    {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap)).map
        (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒮.ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint h z)).hom.app
        (𝒜.regZeroSetOrientationSheaf k I) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))).map
        (𝒮.regZeroSetOrientationIso k I z).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒮.ofHom_subtypeVal_comp_regZeroSetCircleAct h z).symm).hom.app
            (𝒜.regZeroSetOrientationSheaf k J) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
            (𝒮.regZeroSetOrientationIso k J z).hom) ≫
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom := by
  rw [regZeroSetOrientationIso_def, regZeroSetOrientationIso_def]
  exact pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationPullbackIso
    𝒜 𝒜 k h rfl rfl (𝒮.regLocusCircleAct I z).isLocalHomeomorph
    (𝒮.regLocusCircleAct J z).isLocalHomeomorph (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z)
    (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct J z)
    (𝒮.ofHom_subtypeVal_comp_regZeroSetCircleAct h z)
    (𝒮.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceCircleAct h z)
    (𝒮.ofHom_regLocusSliceCircleAct_comp_subtypeVal h z)
    (𝒮.ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint h z)
    (𝒮.ofHom_regLocusSliceCircleAct_comp_regLocusSliceFootprint h z)
    (by
      rw [← regLocusOrientationIso_def, ← regLocusOrientationIso_def]
      exact 𝒮.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationIso k h z)

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with the
circle.** For finite `I ⊆ J` and `z : Circle`, let `W` be the part of `Z_J` over `X_I^reg`,
`g_W : W → W` the action of `z` on it, `w` its inclusion in `Z_J` and `ψ` its footprint map.
Write `R_X` for the comparison `regZeroSetTwistedOrientationIso` at `X`, from the pullback along
the action of `z` on `Z_X` of the twisted orientation sheaf to that sheaf. Two morphisms from
`w^*` of the twisted sheaf at `J` to `ψ^* z^*` of the twisted sheaf at `I` agree:

* `w^*` of the inverse of `R_J`, then the identification `w^* z^* ≅ g_W^* w^*` of
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the inclusions
  (`ofHom_subtypeVal_comp_regZeroSetCircleAct`), then `g_W^*` of
  `regZeroSetSliceOrientationIso`, then the identification `g_W^* ψ^* ≅ ψ^* z^*` for the square
  of the footprint maps (`ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint`);
* `regZeroSetSliceOrientationIso`, then `ψ^*` of the inverse of `R_I`. -/
theorem pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).map
        (𝒮.regZeroSetTwistedOrientationIso k J z).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒮.ofHom_subtypeVal_comp_regZeroSetCircleAct h z).symm).inv.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k J)) ≫
      (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap)).map
        (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒮.ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint h z)).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) =
    (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprint h))).map
        (𝒮.regZeroSetTwistedOrientationIso k I z).inv := by
  have hΦ := 𝒮.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso
    k h z
  rw [regZeroSetOrientationIso_def, regZeroSetOrientationIso_def] at hΦ
  rw [regZeroSetTwistedOrientationIso_def, regZeroSetTwistedOrientationIso_def]
  exact
    𝒜.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso
      𝒜 k h _ _ _ _ (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct I z)
      (𝒮.ofHom_subtypeVal_comp_regLocusCircleAct J z)
      (𝒮.ofHom_subtypeVal_comp_regZeroSetCircleAct h z).symm
      (𝒮.ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint h z) hΦ

end CommRing

end SymplecticGeometry.CircleEquivariantAtlas

end
