/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import TauCeti.Topology.Homeomorph.SetCongr

/-!
# A slice of a slice

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, for models `I` of `T` and `I₂` of the slice, so that each normal slice chart `e` of it
takes values in `(F₁ × F₂) × H₂`. This file cuts `C` out of `T` in two steps, each by a normal
coordinate.

* **The first step.** `SymplecticGeometry.IsNormalCoordinate.fstSlice` is the set `C₁` of the
  points of the sources of the charts `SymplecticGeometry.IsNormalCoordinate.chart` at which the
  first component `ν₁ = (ν ·).1` vanishes. It contains `C`
  (`SymplecticGeometry.IsNormalCoordinate.subset_fstSlice`). Followed by the reassociation
  `(F₁ × F₂) × H₂ ≃ₜ F₁ × (F₂ × H₂)`, the charts of `ν` are normal slice charts of `(ν₁, C₁)` for
  the model `𝓘(𝕜, F₂).prod I₂` of `C₁`
  (`SymplecticGeometry.IsNormalSliceChart.trans_prodAssoc`,
  `SymplecticGeometry.IsNormalCoordinate.fstSliceChart`), so `ν₁` is a normal coordinate of `C₁`
  (`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_fstSlice`).
* **The second step.** With `C₁` charted by the first step
  (`SymplecticGeometry.IsNormalCoordinate.chartedSpace`), the chart of `ν` at a point of `C`, read
  on `C₁`, is the map `y ↦ ((e y).1.2, (e y).2)`
  (`SymplecticGeometry.IsNormalCoordinate.sndSliceChart`), a normal slice chart of the second
  component `ν₂ = (ν ·).2` on `C₁` and of `C₂ = Subtype.val ⁻¹' C`
  (`SymplecticGeometry.IsNormalCoordinate.sndSlice`). So `ν₂` is a normal coordinate of `C₂` in
  `C₁` for the models `𝓘(𝕜, F₂).prod I₂` and `I₂`
  (`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_sndSlice`).
* **The slice inside the slice is the slice.** Tau Ceti's homeomorphism
  `Homeomorph.Set.preimageVal` identifies `C₂` with `C`. Its inverse sends the manifold interior
  of `C` to that of `C₂`, for the charts of `C` that `ν` gives and those of `C₂` that the second
  step gives (`SymplecticGeometry.IsNormalCoordinate.sndSliceChartedSpace`,
  `SymplecticGeometry.IsNormalCoordinate.preimageVal_symm_mem_interior_iff`): in both, the
  manifold interior is the trace of that of `T`
  (`SymplecticGeometry.IsNormalCoordinate.mem_interior_sndSlice_iff`).

The proofs read the interiors through `SymplecticGeometry.IsNormalCoordinate.mem_interior_iff`,
and the charts on `C₁` through Tau Ceti's `TauCeti.IsSliceChart.subtypeChart`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3.
-/

public section

open Set Topology Manifold


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {F₁ : Type*} [TopologicalSpace F₁] [Zero F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂]

namespace SymplecticGeometry

namespace IsNormalSliceChart

/-- **Splitting off the first factor of a normal coordinate.** Followed by the reassociation
`(F₁ × F₂) × H₂ ≃ₜ F₁ × (F₂ × H₂)`, a normal slice chart `e` of `(ν, C)` with
`ν : T → F₁ × F₂` is a normal slice chart, for the model `𝓘(𝕜, F₂).prod I₂`, of the first
component `(ν ·).1` and of any set `C₁` that is its zero set on the source of `e`. -/
theorem trans_prodAssoc [NormedSpace 𝕜 F₂] {ν : T → F₁ × F₂} {C : Set T}
    {e : OpenPartialHomeomorph T ((F₁ × F₂) × H₂)}
    (he : IsNormalSliceChart I I₂ ν C e) {C₁ : Set T}
    (hC₁ : ∀ y ∈ e.source, y ∈ C₁ ↔ (ν y).1 = 0) :
    IsNormalSliceChart I (𝓘(𝕜, F₂).prod I₂) (fun y ↦ (ν y).1) C₁
      (e.trans (Homeomorph.prodAssoc F₁ F₂ H₂).toOpenPartialHomeomorph :
        OpenPartialHomeomorph T (F₁ × ModelProd F₂ H₂)) := by
  have hs (y : T)
      (hy : y ∈ (e.trans (Homeomorph.prodAssoc F₁ F₂ H₂).toOpenPartialHomeomorph).source) :
      y ∈ e.source := by simpa using hy
  refine ⟨fun y hy ↦ ?_, TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simp [← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv, he.fst_eq y (hs y hy)]
  · rw [hC₁ y (hs y hy), ← he.fst_eq y (hs y hy)]
    simp [← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv]
  · rw [he.mem_interior_iff y (hs y hy), ModelWithCorners.range_prod, interior_prod_eq,
      modelWithCornersSelf_coe, range_id, interior_univ]
    simp [← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv, ModelWithCorners.prod_apply]

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {ν : T → F₁ × F₂} {C : Set T} (h : IsNormalCoordinate I I₂ ν C)

/-! ### The first slice -/

/-- **The first slice** `C₁` of a normal coordinate `ν : T → F₁ × F₂` of `C`: the points of the
sources of the charts `IsNormalCoordinate.chart` at which the first component of `ν` vanishes. -/
noncomputable def fstSlice : Set T :=
  (⋃ x : C, (h.chart x).source) ∩ {y | (ν y).1 = 0}

theorem fstSlice_def : h.fstSlice = (⋃ x : C, (h.chart x).source) ∩ {y | (ν y).1 = 0} :=
  (rfl)

theorem mem_fstSlice_iff {y : T} :
    y ∈ h.fstSlice ↔ (∃ x : C, y ∈ (h.chart x).source) ∧ (ν y).1 = 0 := by
  simp [fstSlice_def]

/-- On the source of a chart of `ν`, the first slice is the zero set of the first component of
`ν`. -/
theorem mem_fstSlice_iff_of_mem_source (x : C) {y : T} (hy : y ∈ (h.chart x).source) :
    y ∈ h.fstSlice ↔ (ν y).1 = 0 :=
  h.mem_fstSlice_iff.trans (and_iff_right ⟨x, hy⟩)

/-- The slice lies in the first slice. -/
theorem subset_fstSlice : C ⊆ h.fstSlice := fun x hx ↦ by
  rw [h.mem_fstSlice_iff_of_mem_source ⟨x, hx⟩ (h.mem_chart_source ⟨x, hx⟩),
    ((h.isNormalSliceChart_chart ⟨x, hx⟩).mem_iff (h.mem_chart_source ⟨x, hx⟩)).1 hx,
    Prod.fst_zero]

/-- The chart of `ν` at `x` followed by the reassociation `(F₁ × F₂) × H₂ ≃ₜ F₁ × (F₂ × H₂)`: a
normal slice chart of the first slice (`IsNormalCoordinate.isNormalSliceChart_fstSliceChart`). -/
noncomputable def fstSliceChart (x : C) : OpenPartialHomeomorph T (F₁ × ModelProd F₂ H₂) :=
  (h.chart x).trans (Homeomorph.prodAssoc F₁ F₂ H₂).toOpenPartialHomeomorph

theorem fstSliceChart_def (x : C) :
    h.fstSliceChart x = (h.chart x).trans (Homeomorph.prodAssoc F₁ F₂ H₂).toOpenPartialHomeomorph :=
  (rfl)

@[simp]
theorem fstSliceChart_apply (x : C) (y : T) :
    h.fstSliceChart x y = ((h.chart x y).1.1, ((h.chart x y).1.2, (h.chart x y).2)) := by
  simp [fstSliceChart_def, ← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv]

@[simp]
theorem fstSliceChart_source (x : C) : (h.fstSliceChart x).source = (h.chart x).source := by
  simp [fstSliceChart_def]

/-! ### The second slice -/

/-- **The second slice**: the slice `C`, as a subset of the first slice. Tau Ceti's
`Homeomorph.Set.preimageVal h.subset_fstSlice` identifies it with `C`; the body is exposed so
that this type-checks in other files too. -/
@[expose]
def sndSlice : Set h.fstSlice :=
  Subtype.val ⁻¹' C

theorem sndSlice_def : h.sndSlice = Subtype.val ⁻¹' C :=
  (rfl)

@[simp]
theorem mem_sndSlice_iff {y : h.fstSlice} : y ∈ h.sndSlice ↔ (y : T) ∈ C :=
  Iff.rfl

variable [NormedSpace 𝕜 F₂]

/-! ### The first step -/

/-- The chart of `ν` at a point of `C`, followed by the reassociation, is a normal slice chart of
the first component of `ν` and of the first slice, for the model `𝓘(𝕜, F₂).prod I₂`. -/
theorem isNormalSliceChart_fstSliceChart (x : C) :
    IsNormalSliceChart I (𝓘(𝕜, F₂).prod I₂) (fun y ↦ (ν y).1) h.fstSlice (h.fstSliceChart x) :=
  h.fstSliceChart_def x ▸
    (h.isNormalSliceChart_chart x).trans_prodAssoc fun _ hy ↦ h.mem_fstSlice_iff_of_mem_source x hy

/-- **The first step of a slice of a slice.** For a normal coordinate `ν : T → F₁ × F₂` of `C`,
the first component of `ν` is a normal coordinate of the first slice, for the model
`𝓘(𝕜, F₂).prod I₂` of the first slice, as the charts `IsNormalCoordinate.fstSliceChart`
witness. -/
theorem isNormalCoordinate_fstSlice :
    IsNormalCoordinate I (𝓘(𝕜, F₂).prod I₂) (fun y ↦ (ν y).1) h.fstSlice :=
  isNormalCoordinate_iff.2 fun y hy ↦
    have ⟨x, hx⟩ := (h.mem_fstSlice_iff.1 hy).1
    ⟨h.fstSliceChart x, by simpa using hx, h.isNormalSliceChart_fstSliceChart x⟩

/-! ### The second step -/

/-- The chart `e` of `ν` at `x`, read on the first slice: it sends `y` to `((e y).1.2, (e y).2)`
(`IsNormalCoordinate.sndSliceChart_apply`). -/
noncomputable def sndSliceChart (x : C) : OpenPartialHomeomorph h.fstSlice (F₂ × H₂) :=
  haveI : Nonempty h.fstSlice := ⟨⟨x, h.subset_fstSlice x.property⟩⟩
  (h.isNormalSliceChart_fstSliceChart x).isSliceChart_trans_prodComm.subtypeChart

@[simp]
theorem sndSliceChart_apply (x : C) (y : h.fstSlice) :
    h.sndSliceChart x y = ((h.chart x y).1.2, (h.chart x y).2) := by
  simp [sndSliceChart]

@[simp]
theorem sndSliceChart_source (x : C) :
    (h.sndSliceChart x).source = Subtype.val ⁻¹' (h.chart x).source := by
  simp [sndSliceChart]

/-- The chart of `ν` at a point of `C`, read on the first slice, is a normal slice chart of the
second component of `ν` and of the second slice, for the charts of the first slice that the first
step gives. -/
theorem isNormalSliceChart_sndSliceChart (x : C) :
    @IsNormalSliceChart 𝕜 _ _ _ _ _ _ (𝓘(𝕜, F₂).prod I₂) h.fstSlice _
      h.isNormalCoordinate_fstSlice.chartedSpace _ _ _ _ _ I₂ F₂ _ _
      (fun y ↦ (ν y).2) h.sndSlice (h.sndSliceChart x) := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have hs (y : h.fstSlice) (hy : y ∈ (h.sndSliceChart x).source) :
      (y : T) ∈ (h.chart x).source := by simpa using hy
  refine ⟨fun y hy ↦ ?_, TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [sndSliceChart_apply, ← (h.isNormalSliceChart_chart x).fst_eq y (hs y hy)]
  · have hy₁ := (h.mem_fstSlice_iff_of_mem_source x (hs y hy)).1 y.property
    rw [← (h.isNormalSliceChart_chart x).fst_eq y (hs y hy)] at hy₁
    rw [mem_sndSlice_iff, (h.isNormalSliceChart_chart x).mem_iff (hs y hy), sndSliceChart_apply,
      ← (h.isNormalSliceChart_chart x).fst_eq y (hs y hy)]
    simp [Prod.ext_iff, hy₁]
  · rw [h.isNormalCoordinate_fstSlice.mem_interior_iff,
      (h.isNormalSliceChart_chart x).mem_interior_iff _ (hs y hy), sndSliceChart_apply]

/-- **The second step of a slice of a slice.** For a normal coordinate `ν : T → F₁ × F₂` of `C`,
on the first slice, charted by the first step, the second component of `ν` is a normal coordinate
of the second slice, for the models `𝓘(𝕜, F₂).prod I₂` and `I₂`, as the charts
`IsNormalCoordinate.sndSliceChart` witness. -/
theorem isNormalCoordinate_sndSlice :
    @IsNormalCoordinate 𝕜 _ _ _ _ _ _ (𝓘(𝕜, F₂).prod I₂) h.fstSlice _
      h.isNormalCoordinate_fstSlice.chartedSpace _ _ _ _ _ I₂ F₂ _ _
      (fun y ↦ (ν y).2) h.sndSlice := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  exact isNormalCoordinate_iff.2 fun y hy ↦
    ⟨h.sndSliceChart ⟨y, hy⟩, by simpa using h.mem_chart_source ⟨y, hy⟩,
      h.isNormalSliceChart_sndSliceChart ⟨y, hy⟩⟩

/-! ### The interiors -/

/-- **The charts of the second slice**: the charts `IsNormalCoordinate.chartedSpace` of the
normal coordinate `IsNormalCoordinate.isNormalCoordinate_sndSlice`, built from the normal slice
charts that `IsNormalCoordinate.chart` chooses for it, on the first slice charted in the same way
through `IsNormalCoordinate.isNormalCoordinate_fstSlice`. -/
@[instance_reducible]
noncomputable def sndSliceChartedSpace : ChartedSpace H₂ h.sndSlice :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  h.isNormalCoordinate_sndSlice.chartedSpace

theorem sndSliceChartedSpace_def :
    h.sndSliceChartedSpace =
      letI := h.isNormalCoordinate_fstSlice.chartedSpace
      h.isNormalCoordinate_sndSlice.chartedSpace :=
  (rfl)

/-- A point of the second slice lies in its manifold interior, for its charts
`IsNormalCoordinate.sndSliceChartedSpace`, exactly when it lies in the manifold interior of
`T`. -/
theorem mem_interior_sndSlice_iff (y : h.sndSlice) :
    y ∈ @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ h.sndSlice _ h.sndSliceChartedSpace ↔
      ((y : h.fstSlice) : T) ∈ I.interior T := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  rw [sndSliceChartedSpace_def, h.isNormalCoordinate_sndSlice.mem_interior_iff,
    h.isNormalCoordinate_fstSlice.mem_interior_iff]

/-- The inverse of `Homeomorph.Set.preimageVal`, from `C` onto the second slice, matches the
manifold interiors: that of `C` for its charts `IsNormalCoordinate.chartedSpace`, and that of the
second slice for its charts `IsNormalCoordinate.sndSliceChartedSpace`. -/
theorem preimageVal_symm_mem_interior_iff (x : C) :
    (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x ∈
        @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ h.sndSlice _ h.sndSliceChartedSpace ↔
      x ∈ @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ C _ h.chartedSpace :=
  (h.mem_interior_sndSlice_iff _).trans <| by
    rw [Homeomorph.Set.preimageVal_symm_apply, h.mem_interior_iff]

/-- The inverse of `Homeomorph.Set.preimageVal`, from `C` onto the second slice, pulls the
manifold interior of the second slice, for its charts `IsNormalCoordinate.sndSliceChartedSpace`,
back to that of `C`, for its charts `IsNormalCoordinate.chartedSpace`. -/
theorem preimageVal_symm_preimage_interior :
    (Homeomorph.Set.preimageVal h.subset_fstSlice).symm ⁻¹'
        @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ h.sndSlice _ h.sndSliceChartedSpace =
      @ModelWithCorners.interior _ _ _ _ _ _ _ I₂ C _ h.chartedSpace :=
  Set.ext h.preimageVal_symm_mem_interior_iff

end IsNormalCoordinate

end SymplecticGeometry

end
