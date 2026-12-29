/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# The regular loci and regular zero sets of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in `SymplecticGeometry.Topology.ImplicitAtlas.Shrinking`),
with open embeddings `ι_I : X'_I → X_I` of the thickenings. The map `ι_I` carries the regular locus
`X'_I^reg` into `X_I^reg` and the regular zero set `Z'_I` into `Z_I`, and both restrictions are
open embeddings. This file makes these maps and the facts that relate them to the structure that
the chart orientation sheaves of the two atlases are built from
(`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`), as
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic` does for a relabelled atlas,
where the maps are homeomorphisms.

* `TauCeti.ImplicitAtlas.Core.Shrinking.regLocusMap`: the map `X'_I^reg → X_I^reg`, an
  open embedding (`isOpenEmbedding_regLocusMap`) that intertwines the actions of `Γ_I`
  (`regLocusMap_regLocusAct`). The two regular loci are modelled on the same space, since
  `TauCeti.ImplicitAtlasWithBoundary.regLocusDim` depends only on the obstruction spaces and the
  virtual dimension (`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_eq_regLocusDim`, in
  `SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart`).
* `TauCeti.ImplicitAtlas.Core.Shrinking.regZeroSetMap`: the map `Z'_I → Z_I`, an open embedding
  (`isOpenEmbedding_regZeroSetMap`), since `Z'_I` is the preimage of `Z_I`
  (`regLocusMap_mem_regZeroSet_iff`). It commutes with the inclusions in the regular loci
  (`ofHom_subtypeVal_comp_regLocusMap`), with the footprint maps
  (`coe_regZeroSetFootprint_regZeroSetMap`) and with the maps to the base
  (`ofHom_regZeroSetMap_comp_regZeroSetToBase`), and it intertwines the actions of `Γ_I`
  (`regZeroSetMap_restrictAction`).
* For `I ⊆ J`, `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regLocusSliceMap` and
  `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regZeroSetSliceMap`: the restrictions of the maps
  at `J` to the slices over the regular loci at `I`. They commute with the footprint maps of the
  slices (`regLocusSliceFootprint_regLocusSliceMap`,
  `ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint`) and with the inclusions of the slices
  (`ofHom_subtypeVal_comp_regZeroSetMap`,
  `ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap`). Unlike `Z'_J`, the slice of `𝒜'` need
  not be the preimage of that of `𝒜`: the regular locus `X'_I^reg` may be smaller than the preimage
  of `X_I^reg`. The second map is still an open embedding
  (`isOpenEmbedding_regZeroSetSliceMap`), since the parts `W_IJ` are open in the regular zero
  sets.
* For `I ⊆ J`, the slice of `X'_J^reg` sits in the preimage of the slice of `X_J^reg`
  (`regLocusSlice_subset_preimage_regLocusSlice`) as an open subset: the inclusion is an open
  embedding (`isOpenEmbedding_inclusion_regLocusSlice`), since on that preimage the slice of
  `X'_J^reg` is cut out by the open condition that the footprint lie in `X'_I^reg`. Followed by
  the restriction of `X'_J^reg → X_J^reg` to the preimage, it is the map of the slices
  (`restrictPreimage_comp_inclusion_regLocusSlice`), which is therefore an open embedding too
  (`isOpenEmbedding_regLocusSliceMap`). On the preimage, `s_(J ∖ I) ∘ ι_J`, the extra obstruction
  of `𝒜'` (`TauCeti.ImplicitAtlas.Core.Shrinking.kuranishiSdiff_thickeningMap`), is a normal
  coordinate (`isNormalCoordinate_kuranishiSdiff_comp_regLocusMap`, from
  `SymplecticGeometry.IsNormalCoordinate.comp_of_finrank_eq`). These are what the naturality of
  the slice isomorphism of `SymplecticGeometry.IsNormalCoordinate` under a local homeomorphism,
  `pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`,
  asks for, with Mathlib's `ContinuousMap.subtypeVal_comp_inclusion` as its second equation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the sheaves on the regular zero sets)
  and §5.2 (shrinkings).
-/

public section

open Set Topology CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlas.Core.Shrinking

section

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-- The restriction `X'_I^reg → X_I^reg` of the open embedding `ι_I : X'_I → X_I` of a shrinking
to the regular loci. -/
def regLocusMap (I : Finset A) : C(𝒜'.regLocus I, 𝒜.regLocus I) :=
  ContinuousMap.restrictMapsTo ⟨S.thickeningMap I, (S.isOpenEmbedding_thickeningMap I).continuous⟩
    (mapsTo_iff_subset_preimage.2 (S.regLocus_subset_preimage_regLocus I))

/-- The map `X'_I^reg → X_I^reg` is `ι_I` on points. -/
@[simp]
theorem coe_regLocusMap_apply (I : Finset A) (x : 𝒜'.regLocus I) :
    (S.regLocusMap I x : T I) = S.thickeningMap I x :=
  (rfl)

/-- The map `X'_I^reg → X_I^reg` of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regLocusMap (I : Finset A) : IsOpenEmbedding (S.regLocusMap I) :=
  (S.isOpenEmbedding_thickeningMap I).restrict
    (mapsTo_iff_subset_preimage.2 (S.regLocus_subset_preimage_regLocus I)) (𝒜'.isOpen_regLocus I)

/-- The map `X'_I^reg → X_I^reg` intertwines the actions of `g ∈ Γ_I` on the two regular loci. -/
@[simp]
theorem regLocusMap_regLocusAct (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜'.regLocus I) :
    S.regLocusMap I (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (S.regLocusMap I x) := by
  refine Subtype.ext ?_
  rw [coe_regLocusMap_apply, coe_regLocusAct_apply, coe_regLocusAct_apply, coe_regLocusMap_apply,
    S.thickeningMap_act]

/-- A point of `X'_I^reg` is a regular zero of `𝒜'` exactly when its image in `X_I^reg` is a
regular zero of `𝒜`: the regular zero set `Z'_I` is the preimage of `Z_I`. -/
theorem regLocusMap_mem_regZeroSet_iff (I : Finset A) (x : 𝒜'.regLocus I) :
    S.regLocusMap I x ∈ 𝒜.regZeroSet I ↔ x ∈ 𝒜'.regZeroSet I := by
  rw [mem_regZeroSet, mem_regZeroSet, coe_regLocusMap_apply,
    S.thickeningMap_mem_kuranishiZeroSet_iff]

/-- The restriction `Z'_I → Z_I` of the open embedding `ι_I` of a shrinking to the regular zero
sets. -/
def regZeroSetMap (I : Finset A) : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I) :=
  (S.regLocusMap I).restrictMapsTo fun x hx ↦ (S.regLocusMap_mem_regZeroSet_iff I x).2 hx

/-- The map `Z'_I → Z_I` is the map `X'_I^reg → X_I^reg` on points. -/
@[simp]
theorem coe_regZeroSetMap_apply (I : Finset A) (x : 𝒜'.regZeroSet I) :
    (S.regZeroSetMap I x : 𝒜.regLocus I) = S.regLocusMap I x :=
  (rfl)

/-- The map `Z'_I → Z_I` of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regZeroSetMap (I : Finset A) : IsOpenEmbedding (S.regZeroSetMap I) :=
  (S.isOpenEmbedding_regLocusMap I).restrict_of_mem_iff (S.regLocusMap_mem_regZeroSet_iff I)

/-- The map `Z'_I → Z_I` commutes with the footprint maps `Z'_I → V'_I` and `Z_I → V_I`, read
in `X`, where `V'_I ⊆ V_I` (`TauCeti.ImplicitAtlas.Core.Shrinking.footprint_subset`). -/
theorem coe_regZeroSetFootprint_regZeroSetMap (I : Finset A) (x : 𝒜'.regZeroSet I) :
    (𝒜.regZeroSetFootprint I (S.regZeroSetMap I x) : X) = 𝒜'.regZeroSetFootprint I x := by
  rw [coe_regZeroSetFootprint_apply, coe_regZeroSetFootprint_apply,
    ← S.baseHomeomorph_thickeningMap, S.thickeningMap_footprintMap_mk]
  simp only [coe_regZeroSetMap_apply, coe_regLocusMap_apply]

/-- The map `Z'_I → Z_I` intertwines the actions of `g ∈ Γ_I` on the two regular zero sets. -/
theorem regZeroSetMap_restrictAction (I : Finset A) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜'.regZeroSet I)) :
    S.regZeroSetMap I
        (restrictAction (Y := TopCat.of (𝒜'.regLocus I)) (𝒜'.regLocusAct I) (𝒜'.regZeroSet I)
          (𝒜'.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (S.regZeroSetMap I x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetMap_apply, restrictAction_apply_coe, restrictAction_apply_coe,
    coe_regZeroSetMap_apply, regLocusMap_regLocusAct]

end

/-! ### The inclusions of the regular zero sets

A square of morphisms of `TopCat` asks the thickenings of the two atlases to live in one
universe. -/

section

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-- The square of the inclusions of the regular zero sets in the regular loci, the map
`X'_I^reg → X_I^reg` and the map `Z'_I → Z_I` commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regLocusMap (I : Finset A) :
    ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom (S.regLocusMap I) =
      ofHom (S.regZeroSetMap I) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply,
    coe_regZeroSetMap_apply]

end

/-! ### The maps to the base

The maps `Z_I → X` are morphisms of `TopCat`, which asks `X` to live in the universe of the
thickenings. -/

section

variable {A : Type*} [DecidableEq A] {X : Type w} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-- The map `Z'_I → Z_I` of a shrinking commutes with the maps `Z'_I → X` and `Z_I → X`. -/
theorem regZeroSetToBase_regZeroSetMap (I : Finset A) (x : 𝒜'.regZeroSet I) :
    𝒜.regZeroSetToBase I (S.regZeroSetMap I x) = 𝒜'.regZeroSetToBase I x := by
  rw [regZeroSetToBase_apply, regZeroSetToBase_apply, coe_regZeroSetFootprint_regZeroSetMap]

/-- The map `Z'_I → Z_I` of a shrinking followed by the map `Z_I → X` of `𝒜` is the map
`Z'_I → X` of `𝒜'`, as morphisms of `TopCat`. -/
theorem ofHom_regZeroSetMap_comp_regZeroSetToBase (I : Finset A) :
    ofHom (S.regZeroSetMap I) ≫ 𝒜.regZeroSetToBase I = 𝒜'.regZeroSetToBase I := by
  ext x
  exact S.regZeroSetToBase_regZeroSetMap I x

end

end TauCeti.ImplicitAtlas.Core.Shrinking

/-! ### The slices over the regular loci -/

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)

/-- For `I ⊆ J`, the map `X'_J^reg → X_J^reg` of a shrinking carries the slice of `X'_J^reg`
over `X'_I^reg` into the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusMap_mem_regLocusSlice {I J : Finset A} (h : I ⊆ J) {y : 𝒜'.regLocus J}
    (hy : y ∈ 𝒜'.regLocusSlice h) : S.regLocusMap J y ∈ 𝒜.regLocusSlice h := by
  obtain ⟨hy, hreg⟩ := 𝒜'.mem_regLocusSlice.1 hy
  refine 𝒜.mem_regLocusSlice.2 ⟨S.thickeningMap_mem_kuranishiZeroSet_iff.2 hy, ?_⟩
  have h' := S.regLocus_subset_preimage_regLocus I hreg
  rwa [mem_preimage, S.thickeningMap_footprintMap_mk] at h'

/-- For `I ⊆ J`, the restriction of the map `X'_J^reg → X_J^reg` of a shrinking to the slices
over `X'_I^reg` and `X_I^reg`. -/
def regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    C(𝒜'.regLocusSlice h, 𝒜.regLocusSlice h) :=
  (S.regLocusMap J).restrictMapsTo fun _ hy ↦ S.regLocusMap_mem_regLocusSlice h hy

/-- The map of the slices of the regular loci is the map `X'_J^reg → X_J^reg` on points. -/
@[simp]
theorem coe_regLocusSliceMap_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜'.regLocusSlice h) :
    (S.regLocusSliceMap h y : 𝒜.regLocus J) = S.regLocusMap J y :=
  (rfl)

/-- For `I ⊆ J`, the map of the slices of the regular loci and the map `X'_I^reg → X_I^reg`
commute with the footprint maps of the slices. -/
theorem regLocusSliceFootprint_regLocusSliceMap {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜'.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h (S.regLocusSliceMap h y) =
      S.regLocusMap I (𝒜'.regLocusSliceFootprint h y) := by
  refine Subtype.ext ?_
  rw [coe_regLocusSliceFootprint_apply, ImplicitAtlas.Core.Shrinking.coe_regLocusMap_apply,
    coe_regLocusSliceFootprint_apply, S.thickeningMap_footprintMap_mk]
  simp only [coe_regLocusSliceMap_apply, ImplicitAtlas.Core.Shrinking.coe_regLocusMap_apply]

/-- `regLocusSliceFootprint_regLocusSliceMap` as a square of morphisms of `TopCat`: the map of
the slices followed by the footprint map of `𝒜` is the footprint map of `𝒜'` followed by the map
`X'_I^reg → X_I^reg`. -/
theorem ofHom_regLocusSliceMap_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (S.regLocusSliceMap h) ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom (𝒜'.regLocusSliceFootprint h) ≫ ofHom (S.regLocusMap I) := by
  ext y
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    S.regLocusSliceFootprint_regLocusSliceMap h y]

/-- The square of the inclusions of the slices in the regular loci at `J`, the map of the slices
and the map `X'_J^reg → X_J^reg` of a shrinking commutes, as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceMap_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    ofHom (S.regLocusSliceMap h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜'.regLocusSlice h)) ≫ ofHom (S.regLocusMap J) :=
  congrArg ofHom (ContinuousMap.subtypeVal_comp_restrictMapsTo _ _)

/-- For `I ⊆ J`, the slice of `X'_J^reg` over `X'_I^reg` lies in the preimage, under the map
`X'_J^reg → X_J^reg` of a shrinking, of the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusSlice_subset_preimage_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜'.regLocusSlice h ⊆ S.regLocusMap J ⁻¹' 𝒜.regLocusSlice h :=
  fun _ ↦ S.regLocusMap_mem_regLocusSlice h

/-- For `I ⊆ J`, the inclusion of the slice of `X'_J^reg` over `X'_I^reg` in the preimage, under
the map `X'_J^reg → X_J^reg` of a shrinking, of the slice of `X_J^reg` over `X_I^reg` is an open
embedding. That preimage lies in the zero set `Z'_IJ`, and on it the slice of `X'_J^reg` is cut
out by the open condition that the footprint `ψ'_IJ` lie in `X'_I^reg`. -/
theorem isOpenEmbedding_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (inclusion (S.regLocusSlice_subset_preimage_regLocusSlice h)) :=
  .inclusion _ <| 𝒜'.isOpen_preimage_regLocusSlice h fun _ hy ↦
    S.thickeningMap_mem_kuranishiZeroSet_iff.1 (𝒜.mem_regLocusSlice.1 hy).fst

/-- For `I ⊆ J`, the inclusion of the slice of `X'_J^reg` over `X'_I^reg` in the preimage of the
slice of `X_J^reg` over `X_I^reg`, followed by the restriction of the map `X'_J^reg → X_J^reg` to
that preimage, is the map of the slices. -/
theorem restrictPreimage_comp_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    ((S.regLocusMap J).restrictPreimage (𝒜.regLocusSlice h)).comp
        (ContinuousMap.inclusion (S.regLocusSlice_subset_preimage_regLocusSlice h)) =
      S.regLocusSliceMap h :=
  ContinuousMap.ext fun _ ↦ (rfl)

/-- For `I ⊆ J`, the map of the slices of the regular loci of a shrinking is an open embedding:
it is the open embedding of the slice of `X'_J^reg` in the preimage of the slice of `X_J^reg`
(`isOpenEmbedding_inclusion_regLocusSlice`) followed by the restriction of the open embedding
`X'_J^reg → X_J^reg` to that preimage. -/
theorem isOpenEmbedding_regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (S.regLocusSliceMap h) := by
  rw [← S.restrictPreimage_comp_inclusion_regLocusSlice h, ContinuousMap.coe_comp]
  exact ((S.isOpenEmbedding_regLocusMap J).restrictPreimage _).comp
    (S.isOpenEmbedding_inclusion_regLocusSlice h)

/-- **`s_(J ∖ I) ∘ ι_J` is a normal coordinate of the preimage of the slice.** For `I ⊆ J`, with
the charts `regLocusChartedSpace` on the regular loci `X'_J^reg` and `X_J^reg`, the extra
obstruction `s_(J ∖ I)` of `𝒜` composed with the map `X'_J^reg → X_J^reg` of a shrinking is a
normal coordinate of the preimage of the slice of `X_J^reg` over `X_I^reg`, for the model of
`X'_J^reg` and that of `X_I^reg`. This composite is the extra obstruction of `𝒜'`
(`TauCeti.ImplicitAtlas.Core.Shrinking.kuranishiSdiff_thickeningMap`). -/
theorem isNormalCoordinate_kuranishiSdiff_comp_regLocusMap {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜'.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace J
    SymplecticGeometry.IsNormalCoordinate
      (SymplecticGeometry.modelWithCornersHalfSpaceOrSelf.{w} (𝒜'.regLocusDim J))
      (SymplecticGeometry.modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      ((fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) ∘ S.regLocusMap J)
      (S.regLocusMap J ⁻¹' 𝒜.regLocusSlice h) := by
  let := 𝒜'.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace J
  exact (𝒜.isNormalCoordinate_regLocusSlice h).comp_of_finrank_eq
    (S.isOpenEmbedding_regLocusMap J).isLocalHomeomorph
    (by rw [𝒜.regLocusDim_eq_regLocusDim 𝒜' J])

/-- For `I ⊆ J`, the map `Z'_J → Z_J` of a shrinking carries the part `W'_IJ` of `Z'_J` over
`X'_I^reg` into the part `W_IJ` of `Z_J` over `X_I^reg`. -/
theorem regZeroSetMap_mem_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) {x : 𝒜'.regZeroSet J}
    (hx : x ∈ 𝒜'.regZeroSetSlice h) : S.regZeroSetMap J x ∈ 𝒜.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, ImplicitAtlas.Core.Shrinking.coe_regZeroSetMap_apply]
  exact S.regLocusMap_mem_regLocusSlice h (𝒜'.mem_regZeroSetSlice.1 hx)

/-- For `I ⊆ J`, the restriction `W'_IJ → W_IJ` of the map `Z'_J → Z_J` of a shrinking to the
parts of the regular zero sets over `X'_I^reg` and `X_I^reg`. -/
def regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J) :
    C(𝒜'.regZeroSetSlice h, 𝒜.regZeroSetSlice h) :=
  (S.regZeroSetMap J).restrictMapsTo fun _ hx ↦ S.regZeroSetMap_mem_regZeroSetSlice h hx

/-- The map `W'_IJ → W_IJ` is the map `Z'_J → Z_J` on points. -/
@[simp]
theorem coe_regZeroSetSliceMap_apply {I J : Finset A} (h : I ⊆ J) (x : 𝒜'.regZeroSetSlice h) :
    (S.regZeroSetSliceMap h x : 𝒜.regZeroSet J) = S.regZeroSetMap J x :=
  (rfl)

/-- For `I ⊆ J`, the map `W'_IJ → W_IJ` of a shrinking is an open embedding: `W'_IJ` is open in
`Z'_J`, `W_IJ` is open in `Z_J`, and `Z'_J → Z_J` is an open embedding. -/
theorem isOpenEmbedding_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (S.regZeroSetSliceMap h) :=
  (S.isOpenEmbedding_regZeroSetMap J).restrict
    (fun _ hx ↦ S.regZeroSetMap_mem_regZeroSetSlice h hx) (𝒜'.isOpen_regZeroSetSlice h)

/-- For `I ⊆ J`, the maps `W'_IJ → W_IJ` and `Z'_I → Z_I` commute with the footprint maps
`W'_IJ → Z'_I` and `W_IJ → Z_I`. -/
theorem regZeroSetSliceFootprint_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜'.regZeroSetSlice h) :
    𝒜.regZeroSetSliceFootprint h (S.regZeroSetSliceMap h x) =
      S.regZeroSetMap I (𝒜'.regZeroSetSliceFootprint h x) := by
  refine Subtype.ext ?_
  rw [coe_regZeroSetSliceFootprint_apply, ImplicitAtlas.Core.Shrinking.coe_regZeroSetMap_apply,
    coe_regZeroSetSliceFootprint_apply, ← regLocusSliceFootprint_regLocusSliceMap]
  refine congrArg _ (Subtype.ext ?_)
  simp only [coe_regZeroSetSliceInclusion_apply, coe_regLocusSliceMap_apply,
    coe_regZeroSetSliceMap_apply, ImplicitAtlas.Core.Shrinking.coe_regZeroSetMap_apply]

/-- `regZeroSetSliceFootprint_regZeroSetSliceMap` as a square of morphisms of `TopCat`: the map
`W'_IJ → W_IJ` followed by the footprint map of `𝒜` is the footprint map of `𝒜'` followed by the
map `Z'_I → Z_I`. -/
theorem ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    ofHom (S.regZeroSetSliceMap h) ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      ofHom (𝒜'.regZeroSetSliceFootprint h) ≫ ofHom (S.regZeroSetMap I) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    S.regZeroSetSliceFootprint_regZeroSetSliceMap h x]

/-- For `I ⊆ J`, the maps `W'_IJ → W_IJ` and `Z'_J → Z_J` commute with the inclusions of `W'_IJ`
in `Z'_J` and of `W_IJ` in `Z_J`, as a square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetMap {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)) ≫ ofHom (S.regZeroSetMap J) =
      ofHom (S.regZeroSetSliceMap h) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply,
    coe_regZeroSetSliceMap_apply]

/-- For `I ⊆ J`, the square of the inclusions of `W'_IJ` and `W_IJ` in the slices of the regular
loci, the map `W'_IJ → W_IJ` and the map of the slices commutes, as a square of morphisms of
`TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    ofHom (𝒜'.regZeroSetSliceInclusion h) ≫ ofHom (S.regLocusSliceMap h) =
      ofHom (S.regZeroSetSliceMap h) ≫ ofHom (𝒜.regZeroSetSliceInclusion h) := by
  ext x
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom, coe_regLocusSliceMap_apply,
    coe_regZeroSetSliceInclusion_apply, coe_regZeroSetSliceMap_apply,
    ImplicitAtlas.Core.Shrinking.coe_regZeroSetMap_apply]

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
