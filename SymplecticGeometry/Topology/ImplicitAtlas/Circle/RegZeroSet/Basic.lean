/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic

/-!
# The circle acting on the regular loci, regular zero sets and slices

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary (`SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic`). Each `z : Circle` acts on
the thickening `X_I` by the homeomorphism `𝒮.circleAct I z`, which preserves the regular locus
`X_I^reg`, commutes with `Γ_I`, leaves the Kuranishi maps invariant and makes the footprint maps
equivariant. This file restricts these homeomorphisms to the pieces that the chart orientation
sheaves of `𝒜` are built from (`SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf`),
and identifies them with the maps of a map of thickenings, so that each `z` is read as a map of
`𝒜` to itself over the homeomorphism `z • · : X → X`. Each restriction is again an action of
the circle, a monoid hom `Circle →* (S ≃ₜ S)` given by `MonoidHom.restrictHomeomorph`; the
inverse of the homeomorphism at `z` is the one at `z⁻¹`. Each action is jointly continuous
(`continuous_regLocusCircleAct`, `continuous_regZeroSetCircleAct`,
`continuous_regLocusSliceCircleAct`, `continuous_regZeroSetSliceCircleAct`).

The action of a single `z` is a map of thickenings of `𝒜` to itself over `z • ·`,
`SymplecticGeometry.CircleEquivariantAtlas.toThickeningMap`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Defs`). The homeomorphism by which
`z` acts on each of the four pieces below is the map that this map of thickenings induces on it
(`regLocusMap_toThickeningMap`, `regZeroSetMap_toThickeningMap`,
`regLocusSliceMap_toThickeningMap`, `regZeroSetSliceMap_toThickeningMap`). Over `X`, the map of
`Z_I` sends a point over `p` to one over `z • p`
(`regZeroSetToBase_toThickeningMap_regZeroSetMap`). The equivariance,
footprint and inclusion squares of these homeomorphisms are those of
`TauCeti.ImplicitAtlas.Core.ThickeningMap` for `toThickeningMap z`, read through these four
equalities, and are not restated here. The maps of thickenings of `z` are local homeomorphisms
(`isLocalHomeomorph_toThickeningMap_thickeningMap`), so the orientation comparisons along a map
of thickenings (`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`) apply to
`toThickeningMap z`.

* `SymplecticGeometry.CircleEquivariantAtlas.regLocusCircleAct`: the action on `X_I^reg`.
* `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetCircleAct`: the action on the regular zero
  set `Z_I`, which is invariant (`regLocusCircleAct_mem_regZeroSet_iff`).
* For `I ⊆ J`, `SymplecticGeometry.CircleEquivariantAtlas.regLocusSliceCircleAct` and
  `SymplecticGeometry.CircleEquivariantAtlas.regZeroSetSliceCircleAct`: the actions on the slice
  of `X_J^reg` over `X_I^reg` and on the part `W_IJ` of `Z_J` over `X_I^reg`. Both slices are
  invariant, and each is the whole preimage of itself under the action at `J`
  (`preimage_regLocusCircleAct_regLocusSlice`, `preimage_regZeroSetCircleAct_regZeroSetSlice`).
  The extra obstruction `s_(J ∖ I)` is invariant as well (`kuranishiSdiff_regLocusCircleAct`).

The slices are invariant, and not only carried into each other, because `z⁻¹` undoes `z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.2.1 (the equivariant atlases) and
  Definition 4.1.3 (the sheaves on the regular zero sets).
-/

public section

open Set Topology TauCeti TauCeti.ImplicitAtlas
open TauCeti.ImplicitAtlasWithBoundary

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

/-- The maps of thickenings of `z` are local homeomorphisms, since `z` acts on each thickening by
a homeomorphism. -/
theorem isLocalHomeomorph_toThickeningMap_thickeningMap (z : Circle) (I : Finset A) :
    IsLocalHomeomorph ((𝒮.toThickeningMap z).thickeningMap I) := by
  rw [toThickeningMap_thickeningMap]
  exact (𝒮.circleAct I z).isLocalHomeomorph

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
@[simp]
theorem regLocusMap_toThickeningMap (I : Finset A) (z : Circle) :
    (𝒮.toThickeningMap z).regLocusMap I = (𝒮.regLocusCircleAct I z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regLocusMap_apply, toThickeningMap_thickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regLocusCircleAct_apply]

/-- The regular zero set `Z_I` is invariant under the circle. -/
theorem regLocusCircleAct_mem_regZeroSet_iff (I : Finset A) (z : Circle) (x : 𝒜.regLocus I) :
    𝒮.regLocusCircleAct I z x ∈ 𝒜.regZeroSet I ↔ x ∈ 𝒜.regZeroSet I := by
  simp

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
@[simp]
theorem regZeroSetMap_toThickeningMap (I : Finset A) (z : Circle) :
    (𝒮.toThickeningMap z).regZeroSetMap I = (𝒮.regZeroSetCircleAct I z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regZeroSetMap_apply, regLocusMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regZeroSetCircleAct_apply]

/-- The extra obstruction `s_(J ∖ I)`, the normal coordinate of the slices, is invariant under
the circle. -/
theorem kuranishiSdiff_regLocusCircleAct (I J : Finset A) (z : Circle) (y : 𝒜.regLocus J) :
    kuranishiSdiff 𝒜.kuranishi I J (𝒮.regLocusCircleAct J z y : T J) =
      kuranishiSdiff 𝒜.kuranishi I J (y : T J) := by
  rw [coe_regLocusCircleAct_apply, ← toThickeningMap_thickeningMap]
  exact (𝒮.toThickeningMap z).kuranishiSdiff_thickeningMap I (y : T J)

/-- For `I ⊆ J`, the slice of `X_J^reg` over `X_I^reg` is invariant under the circle. -/
theorem regLocusCircleAct_mem_regLocusSlice_iff {I J : Finset A} (h : I ⊆ J) (z : Circle)
    (y : 𝒜.regLocus J) :
    𝒮.regLocusCircleAct J z y ∈ 𝒜.regLocusSlice h ↔ y ∈ 𝒜.regLocusSlice h := by
  -- the slice of `X_J^reg` is mapped into itself by every element of the circle
  have key : ∀ (z : Circle) (y : 𝒜.regLocus J), y ∈ 𝒜.regLocusSlice h →
      𝒮.regLocusCircleAct J z y ∈ 𝒜.regLocusSlice h := fun z y hy ↦ by
    simpa using (𝒮.toThickeningMap z).regLocusMap_mem_regLocusSlice h hy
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
@[simp]
theorem regLocusSliceMap_toThickeningMap {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (𝒮.toThickeningMap z).regLocusSliceMap h =
      (𝒮.regLocusSliceCircleAct h z).toContinuousMap := by
  ext y : 2
  simp only [Core.ThickeningMap.coe_regLocusSliceMap_apply, regLocusMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regLocusSliceCircleAct_apply]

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
@[simp]
theorem regZeroSetSliceMap_toThickeningMap {I J : Finset A} (h : I ⊆ J) (z : Circle) :
    (𝒮.toThickeningMap z).regZeroSetSliceMap h =
      (𝒮.regZeroSetSliceCircleAct h z).toContinuousMap := by
  ext x : 2
  simp only [Core.ThickeningMap.coe_regZeroSetSliceMap_apply, regZeroSetMap_toThickeningMap,
    Homeomorph.coe_toContinuousMap, coe_regZeroSetSliceCircleAct_apply]

end

/-! The map `Z_I → X` is a morphism of `TopCat`, which asks `X` to live in the universe of the
thickenings. -/

section

universe w

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- The map `Z_I → Z_I` of the map of thickenings of `z` sends a point over `p ∈ X` to a point
over `z • p`. -/
theorem regZeroSetToBase_toThickeningMap_regZeroSetMap (z : Circle) (I : Finset A)
    (x : 𝒜.regZeroSet I) :
    𝒜.regZeroSetToBase I ((𝒮.toThickeningMap z).regZeroSetMap I x) =
      z • 𝒜.regZeroSetToBase I x :=
  (𝒮.toThickeningMap z).regZeroSetToBase_regZeroSetMap I x

end

end SymplecticGeometry.CircleEquivariantAtlas

end
