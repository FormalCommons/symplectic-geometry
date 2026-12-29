/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap

/-!
# The circle acting on the regular loci, regular zero sets and slices

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary (`SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic`). Each `z : Circle` acts on
the thickening `X_I` by the homeomorphism `𝒮.circleAct I z`, which preserves the regular locus
`X_I^reg`, commutes with `Γ_I`, leaves the Kuranishi maps invariant and makes the footprint maps
equivariant. This file restricts these homeomorphisms to the pieces that the chart orientation
sheaves of `𝒜` are built from (`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`),
and proves the squares that relate them, so that each `z` can be read as a map of the atlas `𝒜`
to itself over the homeomorphism `z • · : X → X`. Each restriction is again an action of the
circle, a monoid hom `Circle →* (S ≃ₜ S)` given by `MonoidHom.restrictHomeomorph`; the inverse of
the homeomorphism at `z` is the one at `z⁻¹`. Each action is jointly continuous
(`continuous_regLocusCircleAct`, `continuous_regZeroSetCircleAct`,
`continuous_regLocusSliceCircleAct`, `continuous_regZeroSetSliceCircleAct`).

The action of a single `z` is a map of thickenings of `𝒜` to itself over `z • ·`,
`SymplecticGeometry.CircleEquivariantAtlas.toThickeningMap`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap`). The homeomorphism by which `z` acts
on each of the four pieces below is the map that this map of thickenings induces on it
(`regLocusMap_toThickeningMap`, `regZeroSetMap_toThickeningMap`,
`regLocusSliceMap_toThickeningMap`, `regZeroSetSliceMap_toThickeningMap`), and the
equivariance, membership, footprint and inclusion statements below are read off from those of
`TauCeti.ImplicitAtlas.Core.ThickeningMap` through these four equalities. They are kept, stated
for the homeomorphisms, because the orientation comparisons along the circle are built from the
homeomorphisms.

* `SymplecticGeometry.CircleEquivariantAtlas.regLocusCircleAct`: the action on `X_I^reg`, which
  commutes with the action of `Γ_I` (`regLocusCircleAct_regLocusAct`).
* `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetCircleAct`: the action on the regular zero
  set `Z_I`, which is invariant (`regLocusCircleAct_mem_regZeroSet_iff`). It commutes with the
  inclusion in `X_I^reg` (`ofHom_subtypeVal_comp_regLocusCircleAct`) and with the action of
  `Γ_I` (`regZeroSetCircleAct_restrictAction`), and lies over `z • ·` through the footprint map
  and the map `Z_I → X` (`coe_regZeroSetFootprint_regZeroSetCircleAct`,
  `ofHom_regZeroSetCircleAct_comp_regZeroSetToBase`).
* For `I ⊆ J`, `SymplecticGeometry.CircleEquivariantAtlas.regLocusSliceCircleAct` and
  `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetSliceCircleAct`: the actions on the slice
  of `X_J^reg` over `X_I^reg` and on the part `W_IJ` of `Z_J` over `X_I^reg`. Both slices are
  invariant, and each is the whole preimage of itself under the action at `J`
  (`preimage_regLocusCircleAct_regLocusSlice`, `preimage_regZeroSetCircleAct_regZeroSetSlice`).
  The actions commute with the footprint maps of the slices
  (`ofHom_regLocusSliceCircleAct_comp_regLocusSliceFootprint`,
  `ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint`) and with the inclusions of the
  slices (`ofHom_regLocusSliceCircleAct_comp_subtypeVal`,
  `ofHom_subtypeVal_comp_regZeroSetCircleAct`,
  `ofHom_regZeroSetSliceInclusion_comp_regLocusSliceCircleAct`).
* What the slice comparison along local homeomorphisms,
  `TauCeti.ImplicitAtlasWithBoundary`
  `.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationPullbackIso`,
  asks of the maps: the invariance of the extra obstruction `s_(J ∖ I)`
  (`kuranishiSdiff_regLocusCircleAct`), the inclusion of the slice in the preimage of the slice as
  a local homeomorphism (`isLocalHomeomorph_inclusion_regLocusSlice`, a homeomorphism here), and
  its composite with the restriction of the action at `J` to that preimage
  (`restrictPreimage_comp_inclusion_regLocusSlice`).

The slices are invariant, and not only carried into each other, because `z⁻¹` undoes `z`; the
inclusion of a slice in its preimage is therefore a homeomorphism, which is more than the open
embedding that `TauCeti.ImplicitAtlas.Core.ThickeningMap.isOpenEmbedding_inclusion_regLocusSlice`
gives for any map of thickenings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.2.1 (the equivariant atlases) and
  Definition 4.1.3 (the sheaves on the regular zero sets).
-/

public section

open Set Topology CategoryTheory TopCat TauCeti TauCeti.ImplicitAtlas
open TauCeti.ImplicitAtlasWithBoundary

universe w

namespace SymplecticGeometry.CircleEquivariantAtlas

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- The action of `z` on the thickenings, as a map of thickenings of `𝒜` to itself over the
homeomorphism `z • · : X → X`. -/
noncomputable def toThickeningMap (z : Circle) :
    𝒜.toCore.ThickeningMap (Homeomorph.smul z : X ≃ₜ X).toContinuousMap 𝒜.toCore where
  thickeningMap I := 𝒮.circleAct I z
  continuous_thickeningMap I := (𝒮.circleAct I z).continuous
  thickeningMap_act I := 𝒮.circleAct_act I z
  baseHomeomorph_thickeningMap := 𝒮.baseHomeomorph_circleAct z
  kuranishi_thickeningMap I α := 𝒮.kuranishi_circleAct I α z
  regLocus_subset_preimage_regLocus I := 𝒮.circleAct_mem_regLocus I z
  thickeningMap_footprintMap _ _ h x hx := (𝒮.footprintMap_circleAct h z x hx).symm

/-- The map of thickenings of `z` is the action of `z` on each thickening. -/
@[simp]
theorem toThickeningMap_thickeningMap (z : Circle) (I : Finset A) :
    (𝒮.toThickeningMap z).thickeningMap I = 𝒮.circleAct I z :=
  (rfl)

/-- The action of the circle on the regular locus `X_I^reg`: the restriction of its action
`circleAct I` on the thickening `X_I`, which preserves `X_I^reg`. -/
noncomputable def regLocusCircleAct (I : Finset A) :
    Circle →* (𝒜.regLocus I ≃ₜ 𝒜.regLocus I) :=
  (𝒮.circleAct I).restrictHomeomorph _ fun z x ↦ 𝒮.circleAct_mem_regLocus I z x

/-- An element `z` of the circle acts on `X_I^reg` as it acts on `X_I`. -/
@[simp]
theorem coe_regLocusCircleAct_apply (I : Finset A) (z : Circle) (x : 𝒜.regLocus I) :
    (𝒮.regLocusCircleAct I z x : T I) = 𝒮.circleAct I z x :=
  MonoidHom.restrictHomeomorph_apply_coe _ _ _ _ _

/-- The action of the circle on `X_I^reg` is jointly continuous. -/
theorem continuous_regLocusCircleAct (I : Finset A) :
    Continuous fun q : Circle × 𝒜.regLocus I ↦ 𝒮.regLocusCircleAct I q.1 q.2 :=
  MonoidHom.continuous_restrictHomeomorph (𝒮.continuous_circleAct I) _ _

/-- The map `X_I^reg → X_I^reg` of the map of thickenings of `z` is the action of `z` on
`X_I^reg`. -/
theorem regLocusMap_toThickeningMap (I : Finset A) (z : Circle) :
    (𝒮.toThickeningMap z).regLocusMap I = (𝒮.regLocusCircleAct I z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regLocusMap_apply, toThickeningMap_thickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regLocusCircleAct_apply]

/-- The actions of the circle and of `Γ_I` on `X_I^reg` commute. -/
theorem regLocusCircleAct_regLocusAct (I : Finset A) (z : Circle) (g : (α : I) → Γ α)
    (x : 𝒜.regLocus I) :
    𝒮.regLocusCircleAct I z (𝒜.regLocusAct I g x) =
      𝒜.regLocusAct I g (𝒮.regLocusCircleAct I z x) := by
  have := (𝒮.toThickeningMap z).regLocusMap_regLocusAct I g x
  rwa [regLocusMap_toThickeningMap, Homeomorph.coe_toContinuousMap] at this

/-- The regular zero set `Z_I` is invariant under the circle. -/
theorem regLocusCircleAct_mem_regZeroSet_iff (I : Finset A) (z : Circle) (x : 𝒜.regLocus I) :
    𝒮.regLocusCircleAct I z x ∈ 𝒜.regZeroSet I ↔ x ∈ 𝒜.regZeroSet I := by
  have := (𝒮.toThickeningMap z).regLocusMap_mem_regZeroSet_iff I x
  rwa [regLocusMap_toThickeningMap, Homeomorph.coe_toContinuousMap] at this

/-- The action of the circle on the regular zero set `Z_I`: the restriction of its action on
`X_I^reg`. -/
noncomputable def regZeroSetCircleAct (I : Finset A) :
    Circle →* (𝒜.regZeroSet I ≃ₜ 𝒜.regZeroSet I) :=
  (𝒮.regLocusCircleAct I).restrictHomeomorph _ fun z x hx ↦
    (𝒮.regLocusCircleAct_mem_regZeroSet_iff I z x).2 hx

/-- An element `z` of the circle acts on `Z_I` as it acts on `X_I^reg`. -/
@[simp]
theorem coe_regZeroSetCircleAct_apply (I : Finset A) (z : Circle) (x : 𝒜.regZeroSet I) :
    (𝒮.regZeroSetCircleAct I z x : 𝒜.regLocus I) = 𝒮.regLocusCircleAct I z x :=
  MonoidHom.restrictHomeomorph_apply_coe _ _ _ _ _

/-- The action of the circle on `Z_I` is jointly continuous. -/
theorem continuous_regZeroSetCircleAct (I : Finset A) :
    Continuous fun q : Circle × 𝒜.regZeroSet I ↦ 𝒮.regZeroSetCircleAct I q.1 q.2 :=
  MonoidHom.continuous_restrictHomeomorph (𝒮.continuous_regLocusCircleAct I) _ _

/-- The map `Z_I → Z_I` of the map of thickenings of `z` is the action of `z` on `Z_I`. -/
theorem regZeroSetMap_toThickeningMap (I : Finset A) (z : Circle) :
    (𝒮.toThickeningMap z).regZeroSetMap I = (𝒮.regZeroSetCircleAct I z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regZeroSetMap_apply, regLocusMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regZeroSetCircleAct_apply]

/-- The actions of the circle and of `Γ_I` on `Z_I` commute. -/
theorem regZeroSetCircleAct_restrictAction (I : Finset A) (z : Circle) (g : (α : I) → Γ α)
    (x : TopCat.of (𝒜.regZeroSet I)) :
    𝒮.regZeroSetCircleAct I z
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (𝒮.regZeroSetCircleAct I z x) := by
  have := (𝒮.toThickeningMap z).regZeroSetMap_restrictAction I g x
  rwa [regZeroSetMap_toThickeningMap, Homeomorph.coe_toContinuousMap] at this

/-- The footprint map `Z_I → V_I`, read in `X`, carries the action of `z` on `Z_I` to the action
of `z` on `X`. -/
theorem coe_regZeroSetFootprint_regZeroSetCircleAct (I : Finset A) (z : Circle)
    (x : 𝒜.regZeroSet I) :
    (𝒜.regZeroSetFootprint I (𝒮.regZeroSetCircleAct I z x) : X) =
      z • (𝒜.regZeroSetFootprint I x : X) := by
  have := (𝒮.toThickeningMap z).coe_regZeroSetFootprint_regZeroSetMap I x
  rwa [regZeroSetMap_toThickeningMap, Homeomorph.coe_toContinuousMap,
    Homeomorph.coe_toContinuousMap, Homeomorph.smul_apply] at this

end

/-! ### Squares of morphisms of `TopCat`

A square of morphisms of `TopCat` asks the spaces in it to live in one universe. -/

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- The action of `z` on `Z_I` and on `X_I^reg` commutes with the inclusion `Z_I → X_I^reg`, as a
square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regLocusCircleAct (I : Finset A) (z : Circle) :
    ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) ≫
        ofHom (𝒮.regLocusCircleAct I z).toContinuousMap =
      ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) := by
  rw [← regLocusMap_toThickeningMap, ← regZeroSetMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regLocusMap I

end

/-! The squares that go down to the base `X` also ask `X` to live in the universe of the
thickenings. -/

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- The action of `z` on `Z_I` lies over its action on `X`: `z` followed by the map `Z_I → X` is
the map `Z_I → X` followed by `z • ·`. -/
theorem regZeroSetToBase_regZeroSetCircleAct (I : Finset A) (z : Circle) (x : 𝒜.regZeroSet I) :
    𝒜.regZeroSetToBase I (𝒮.regZeroSetCircleAct I z x) = z • 𝒜.regZeroSetToBase I x := by
  have := (𝒮.toThickeningMap z).regZeroSetToBase_regZeroSetMap I x
  rwa [regZeroSetMap_toThickeningMap, Homeomorph.coe_toContinuousMap,
    Homeomorph.coe_toContinuousMap, Homeomorph.smul_apply] at this

/-- `regZeroSetToBase_regZeroSetCircleAct` as a square of morphisms of `TopCat`, with the
homeomorphism `z • ·` of `X`. -/
theorem ofHom_regZeroSetCircleAct_comp_regZeroSetToBase (I : Finset A) (z : Circle) :
    ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap ≫ 𝒜.regZeroSetToBase I =
      𝒜.regZeroSetToBase I ≫ ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap := by
  rw [← regZeroSetMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I

end

/-! ### The slices over the regular loci -/

section

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- The extra obstruction `s_(J ∖ I)`, the normal coordinate of the slices, is invariant under
the circle. -/
theorem kuranishiSdiff_regLocusCircleAct (I J : Finset A) (z : Circle) (y : 𝒜.regLocus J) :
    kuranishiSdiff 𝒜.kuranishi I J (𝒮.regLocusCircleAct J z y : T J) =
      kuranishiSdiff 𝒜.kuranishi I J (y : T J) :=
  funext fun _ ↦ by simp only [kuranishiSdiff_apply, coe_regLocusCircleAct_apply,
    𝒮.kuranishi_circleAct]

/-- For `I ⊆ J`, the slice of `X_J^reg` over `X_I^reg` is invariant under the circle. -/
theorem regLocusCircleAct_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (y : 𝒜.regLocus J) :
    𝒮.regLocusCircleAct J z y ∈ 𝒜.regLocusSlice h ↔ y ∈ 𝒜.regLocusSlice h := by
  -- the slice of `X_J^reg` is mapped into itself by every element of the circle
  have key : ∀ (z : Circle) (y : 𝒜.regLocus J), y ∈ 𝒜.regLocusSlice h →
      𝒮.regLocusCircleAct J z y ∈ 𝒜.regLocusSlice h := fun z y hy ↦ by
    have := (𝒮.toThickeningMap z).regLocusMap_mem_regLocusSlice h hy
    rwa [regLocusMap_toThickeningMap, Homeomorph.coe_toContinuousMap] at this
  refine ⟨fun hy ↦ ?_, key z y⟩
  simpa [← Homeomorph.mul_apply, ← map_mul] using key z⁻¹ _ hy

/-- For `I ⊆ J`, the slice of `X_J^reg` over `X_I^reg` is the whole preimage of itself under the
action of `z` on `X_J^reg`. -/
theorem preimage_regLocusCircleAct_regLocusSlice {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    𝒮.regLocusCircleAct J z ⁻¹' 𝒜.regLocusSlice h = 𝒜.regLocusSlice h :=
  Set.ext (𝒮.regLocusCircleAct_mem_regLocusSlice_iff h z)

/-- For `I ⊆ J`, the action of the circle on the slice of `X_J^reg` over `X_I^reg`: the
restriction of its action on `X_J^reg`. -/
noncomputable def regLocusSliceCircleAct {I J : Finset A} (h : I ⊆ J) :
    Circle →* (𝒜.regLocusSlice h ≃ₜ 𝒜.regLocusSlice h) :=
  (𝒮.regLocusCircleAct J).restrictHomeomorph _ fun z y hy ↦
    (𝒮.regLocusCircleAct_mem_regLocusSlice_iff h z y).2 hy

/-- An element `z` of the circle acts on the slice as it acts on `X_J^reg`. -/
@[simp]
theorem coe_regLocusSliceCircleAct_apply {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (y : 𝒜.regLocusSlice h) :
    (𝒮.regLocusSliceCircleAct h z y : 𝒜.regLocus J) = 𝒮.regLocusCircleAct J z y :=
  MonoidHom.restrictHomeomorph_apply_coe _ _ _ _ _

/-- For `I ⊆ J`, the action of the circle on the slice of `X_J^reg` over `X_I^reg` is jointly
continuous. -/
theorem continuous_regLocusSliceCircleAct {I J : Finset A} (h : I ⊆ J) :
    Continuous fun q : Circle × 𝒜.regLocusSlice h ↦ 𝒮.regLocusSliceCircleAct h q.1 q.2 :=
  MonoidHom.continuous_restrictHomeomorph (𝒮.continuous_regLocusCircleAct J) _ _

/-- For `I ⊆ J`, the map of the slices of the regular loci of the map of thickenings of `z` is the
action of `z` on the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusSliceMap_toThickeningMap {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (𝒮.toThickeningMap z).regLocusSliceMap h =
      (𝒮.regLocusSliceCircleAct h z).toContinuousMap := by
  ext y : 2
  simp only [Core.ThickeningMap.coe_regLocusSliceMap_apply, regLocusMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regLocusSliceCircleAct_apply]

/-- For `I ⊆ J`, the footprint map of the slice of `X_J^reg` over `X_I^reg` intertwines the
actions of the circle on the slice and on `X_I^reg`. -/
theorem regLocusSliceFootprint_regLocusSliceCircleAct {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h (𝒮.regLocusSliceCircleAct h z y) =
      𝒮.regLocusCircleAct I z (𝒜.regLocusSliceFootprint h y) := by
  have := (𝒮.toThickeningMap z).regLocusSliceFootprint_regLocusSliceMap h y
  rwa [regLocusSliceMap_toThickeningMap, regLocusMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap] at this

/-- `regLocusSliceFootprint_regLocusSliceCircleAct` as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceCircleAct_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J)
    (z : Circle) :
    ofHom (𝒮.regLocusSliceCircleAct h z).toContinuousMap ≫
        ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom (𝒜.regLocusSliceFootprint h) ≫ ofHom (𝒮.regLocusCircleAct I z).toContinuousMap := by
  rw [← regLocusSliceMap_toThickeningMap, ← regLocusMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_regLocusSliceMap_comp_regLocusSliceFootprint h

/-- The action of `z` on the slice and on `X_J^reg` commutes with the inclusion of the slice in
`X_J^reg`, as a square of morphisms of `TopCat`. -/
theorem ofHom_regLocusSliceCircleAct_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    ofHom (𝒮.regLocusSliceCircleAct h z).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) ≫
        ofHom (𝒮.regLocusCircleAct J z).toContinuousMap := by
  rw [← regLocusSliceMap_toThickeningMap, ← regLocusMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_regLocusSliceMap_comp_subtypeVal h

/-- For `I ⊆ J`, the inclusion of the slice of `X_J^reg` over `X_I^reg` in its preimage under the
action of `z` is a local homeomorphism: the two sets are equal
(`preimage_regLocusCircleAct_regLocusSlice`). -/
theorem isLocalHomeomorph_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    IsLocalHomeomorph
      (ContinuousMap.inclusion (𝒮.preimage_regLocusCircleAct_regLocusSlice h z).ge) :=
  (Homeomorph.setCongr (𝒮.preimage_regLocusCircleAct_regLocusSlice h z).symm).isLocalHomeomorph

/-- For `I ⊆ J`, the inclusion of the slice of `X_J^reg` over `X_I^reg` in its preimage under the
action of `z`, followed by the restriction of that action to the preimage, is the action of `z`
on the slice. -/
theorem restrictPreimage_comp_inclusion_regLocusSlice {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    ((𝒮.regLocusCircleAct J z).toContinuousMap.restrictPreimage (𝒜.regLocusSlice h)).comp
        (ContinuousMap.inclusion (𝒮.preimage_regLocusCircleAct_regLocusSlice h z).ge) =
      (𝒮.regLocusSliceCircleAct h z).toContinuousMap :=
  ContinuousMap.ext fun y ↦ Subtype.ext (𝒮.coe_regLocusSliceCircleAct_apply h z y).symm

/-- For `I ⊆ J`, the part `W_IJ` of `Z_J` over `X_I^reg` is invariant under the circle. -/
theorem regZeroSetCircleAct_mem_regZeroSetSlice_iff {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (x : 𝒜.regZeroSet J) :
    𝒮.regZeroSetCircleAct J z x ∈ 𝒜.regZeroSetSlice h ↔ x ∈ 𝒜.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, coe_regZeroSetCircleAct_apply,
    regLocusCircleAct_mem_regLocusSlice_iff]

/-- For `I ⊆ J`, the part `W_IJ` of `Z_J` over `X_I^reg` is the whole preimage of itself under
the action of `z` on `Z_J`. -/
theorem preimage_regZeroSetCircleAct_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    𝒮.regZeroSetCircleAct J z ⁻¹' 𝒜.regZeroSetSlice h = 𝒜.regZeroSetSlice h :=
  Set.ext (𝒮.regZeroSetCircleAct_mem_regZeroSetSlice_iff h z)

/-- For `I ⊆ J`, the action of the circle on the part `W_IJ` of `Z_J` over `X_I^reg`: the
restriction of its action on `Z_J`. -/
noncomputable def regZeroSetSliceCircleAct {I J : Finset A} (h : I ⊆ J) :
    Circle →* (𝒜.regZeroSetSlice h ≃ₜ 𝒜.regZeroSetSlice h) :=
  (𝒮.regZeroSetCircleAct J).restrictHomeomorph _ fun z x hx ↦
    (𝒮.regZeroSetCircleAct_mem_regZeroSetSlice_iff h z x).2 hx

/-- An element `z` of the circle acts on `W_IJ` as it acts on `Z_J`. -/
@[simp]
theorem coe_regZeroSetSliceCircleAct_apply {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒮.regZeroSetSliceCircleAct h z x : 𝒜.regZeroSet J) = 𝒮.regZeroSetCircleAct J z x :=
  MonoidHom.restrictHomeomorph_apply_coe _ _ _ _ _

/-- For `I ⊆ J`, the action of the circle on the part `W_IJ` of `Z_J` over `X_I^reg` is jointly
continuous. -/
theorem continuous_regZeroSetSliceCircleAct {I J : Finset A} (h : I ⊆ J) :
    Continuous fun q : Circle × 𝒜.regZeroSetSlice h ↦ 𝒮.regZeroSetSliceCircleAct h q.1 q.2 :=
  MonoidHom.continuous_restrictHomeomorph (𝒮.continuous_regZeroSetCircleAct J) _ _

/-- For `I ⊆ J`, the map `W_IJ → W_IJ` of the map of thickenings of `z` is the action of `z` on
`W_IJ`. -/
theorem regZeroSetSliceMap_toThickeningMap {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (𝒮.toThickeningMap z).regZeroSetSliceMap h =
      (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regZeroSetSliceMap_apply, regZeroSetMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regZeroSetSliceCircleAct_apply]

/-- For `I ⊆ J`, the footprint map `W_IJ → Z_I` intertwines the actions of the circle on `W_IJ`
and on `Z_I`. -/
theorem regZeroSetSliceFootprint_regZeroSetSliceCircleAct {I J : Finset A} (h : I ⊆ J)
    (z : Circle) (x : 𝒜.regZeroSetSlice h) :
    𝒜.regZeroSetSliceFootprint h (𝒮.regZeroSetSliceCircleAct h z x) =
      𝒮.regZeroSetCircleAct I z (𝒜.regZeroSetSliceFootprint h x) := by
  have := (𝒮.toThickeningMap z).regZeroSetSliceFootprint_regZeroSetSliceMap h x
  rwa [regZeroSetSliceMap_toThickeningMap, regZeroSetMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap] at this

/-- `regZeroSetSliceFootprint_regZeroSetSliceCircleAct` as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceCircleAct_comp_regZeroSetSliceFootprint {I J : Finset A}
    (h : I ⊆ J) (z : Circle) :
    ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap ≫
        ofHom (𝒜.regZeroSetSliceFootprint h) =
      ofHom (𝒜.regZeroSetSliceFootprint h) ≫
        ofHom (𝒮.regZeroSetCircleAct I z).toContinuousMap := by
  rw [← regZeroSetSliceMap_toThickeningMap, ← regZeroSetMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h

/-- The action of `z` on `W_IJ` and on `Z_J` commutes with the inclusion of `W_IJ` in `Z_J`, as a
square of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_comp_regZeroSetCircleAct {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) ≫
        ofHom (𝒮.regZeroSetCircleAct J z).toContinuousMap =
      ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) := by
  rw [← regZeroSetSliceMap_toThickeningMap, ← regZeroSetMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regZeroSetMap h

/-- The action of `z` on `W_IJ` and on the slice of `X_J^reg` over `X_I^reg` commutes with the
inclusion `regZeroSetSliceInclusion`, as a square of morphisms of `TopCat`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_regLocusSliceCircleAct {I J : Finset A} (h : I ⊆ J)
    (z : Circle) :
    ofHom (𝒜.regZeroSetSliceInclusion h) ≫ ofHom (𝒮.regLocusSliceCircleAct h z).toContinuousMap =
      ofHom (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap ≫
        ofHom (𝒜.regZeroSetSliceInclusion h) := by
  rw [← regLocusSliceMap_toThickeningMap, ← regZeroSetSliceMap_toThickeningMap]
  exact (𝒮.toThickeningMap z).ofHom_regZeroSetSliceInclusion_comp_regLocusSliceMap h

end

end SymplecticGeometry.CircleEquivariantAtlas

end
