/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import TauCeti.Topology.Homeomorph.SetCongr

/-!
# A slice of a slice

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, for models `I` of `T` and `I₂` of the slice, so that each normal slice chart `e` of it
takes values in `(F₁ × F₂) × H₂`. This file cuts `C` out of `T` in two steps, each by a normal
coordinate.

* **The first step.** `SymplecticGeometry.IsNormalCoordinate.fstSlice` is the set `C₁` of the
  points of the chart domain `SymplecticGeometry.IsNormalCoordinate.chartDomain` of `ν`, the union
  of the sources of the charts `SymplecticGeometry.IsNormalCoordinate.chart`, at which the first
  component `ν₁ = (ν ·).1` vanishes. It contains `C`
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
  `Homeomorph.Set.preimageVal` identifies `C₂` with `C`; typed with domain `C₂`, it is
  `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph`, so that instance search finds the
  charts of `C₂` on its domain. Its inverse sends the manifold interior
  of `C` to that of `C₂`, for the charts of `C` that `ν` gives and those of `C₂` that the second
  step gives (`SymplecticGeometry.IsNormalCoordinate.sndSliceChartedSpace`,
  `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph_symm_mem_interior_iff`): in both, the
  manifold interior is the trace of that of `T`
  (`SymplecticGeometry.IsNormalCoordinate.mem_interior_sndSlice_iff`).
* **The product charts.** Let `e` be the chart of `ν` at `x`, and `Ψ`, `Ψ₁`, `Ψ₂` the product
  charts (`SymplecticGeometry.IsNormalSliceChart.productChart`) of `e`, of the chart of the first
  step and of that of the second. Then `Ψ ((u₁, u₂), c) = Ψ₁ (u₁, Ψ₂ (u₂, c))`, with `c` carried
  to the second slice, as soon as `((0, u₂), (e c).2)` lies in the target of `e`
  (`SymplecticGeometry.IsNormalCoordinate.productChart_chart_apply_eq_productChart_fstSliceChart`).
  This condition decides whether `(u₂, c)` lies in the source of `Ψ₂`
  (`SymplecticGeometry.IsNormalCoordinate.mem_productChart_sndSliceChart_source_iff`);
  it does not follow from `((u₁, u₂), c)` lying in the source of `Ψ`. Where both hold,
  `(u₁, Ψ₂ (u₂, c))` lies in the source of `Ψ₁`
  (`SymplecticGeometry.IsNormalCoordinate.mem_productChart_fstSliceChart_source`),
  and these points form an open set
  (`SymplecticGeometry.IsNormalCoordinate.productChartSliceSource`), which contains `((0, 0), x)`
  when `x` is an interior point of `T`. The pairs `(u₂, c)` in the source of `Ψ₂`, with `c`
  carried to the second slice, form an open set `V ⊆ F₂ × C`
  (`SymplecticGeometry.IsNormalCoordinate.sndSliceProductChartSource`), which contains `(u₂, c)`
  for each point `((u₁, u₂), c)` of the previous one, and `Ψ₂` restricts to a map `V → C₁`
  (`SymplecticGeometry.IsNormalCoordinate.sndSliceProductChartMap`) that sends only `(0, x)` to
  `x`.

The proofs read the interiors through `SymplecticGeometry.IsNormalCoordinate.mem_interior_iff`,
and the charts on `C₁` through Tau Ceti's `TauCeti.IsSliceChart.subtypeChart`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  virtual orientation sheaf, whose compatibility with the footprint maps `ψ_IJ` of an implicit atlas
  involves the zero set of `s_(J∖I)` in `X_J^reg` over `X_I^reg`, a slice, and, for
  `ψ_IJ ψ_JK = ψ_IK`, a slice of a slice).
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
chart domain of `ν` (`IsNormalCoordinate.chartDomain`) at which the first component of `ν`
vanishes. -/
noncomputable def fstSlice : Set T :=
  (h.chartDomain : Set T) ∩ {y | (ν y).1 = 0}

theorem fstSlice_def : h.fstSlice = (h.chartDomain : Set T) ∩ {y | (ν y).1 = 0} :=
  (rfl)

theorem mem_fstSlice_iff {y : T} : y ∈ h.fstSlice ↔ y ∈ h.chartDomain ∧ (ν y).1 = 0 := by
  rw [fstSlice_def, mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq]

/-- On the source of a chart of `ν`, the first slice is the zero set of the first component of
`ν`. -/
theorem mem_fstSlice_iff_of_mem_source (x : C) {y : T} (hy : y ∈ (h.chart x).source) :
    y ∈ h.fstSlice ↔ (ν y).1 = 0 :=
  h.mem_fstSlice_iff.trans (and_iff_right (h.chart_source_subset_chartDomain x hy))

/-- The slice lies in the first slice. -/
theorem subset_fstSlice : C ⊆ h.fstSlice := fun x hx ↦
  h.mem_fstSlice_iff.2 ⟨h.subset_chartDomain hx, by
    rw [(h.mem_iff_of_mem_chartDomain (h.subset_chartDomain hx)).1 hx, Prod.fst_zero]⟩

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

@[simp]
theorem fstSliceChart_target (x : C) :
    (h.fstSliceChart x).target = {p | ((p.1, p.2.1), p.2.2) ∈ (h.chart x).target} := by
  ext p
  simp only [fstSliceChart_def, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    PartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, ← Homeomorph.coe_symm_toEquiv,
    Homeomorph.prodAssoc_toEquiv, subset_univ, inf_of_le_right, mem_preimage, mem_ofPred_eq]
  rw [Equiv.prodAssoc_symm_apply]

@[simp]
theorem fstSliceChart_symm_apply (x : C) (p : F₁ × ModelProd F₂ H₂) :
    (h.fstSliceChart x).symm p = (h.chart x).symm ((p.1, p.2.1), p.2.2) := by
  simp only [fstSliceChart_def, OpenPartialHomeomorph.coe_trans_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, ← Homeomorph.coe_symm_toEquiv,
    Homeomorph.prodAssoc_toEquiv, Function.comp_apply]
  rw [Equiv.prodAssoc_symm_apply]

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

/-- The first slice is nonempty when the slice is, since it contains the slice. -/
instance nonempty_fstSlice [Nonempty C] : Nonempty h.fstSlice :=
  have ⟨x⟩ := ‹Nonempty C›
  ⟨⟨x, h.subset_fstSlice x.property⟩⟩

/-- The second slice is nonempty when the slice is. -/
instance nonempty_sndSlice [Nonempty C] : Nonempty h.sndSlice :=
  have ⟨x⟩ := ‹Nonempty C›
  ⟨⟨⟨x, h.subset_fstSlice x.property⟩, x.property⟩⟩

/-- **The second slice is the slice**: Tau Ceti's `Homeomorph.Set.preimageVal h.subset_fstSlice`,
with its domain typed as the second slice, so that instance search finds the structures that are
given on `h.sndSlice`, such as its charts `IsNormalCoordinate.sndSliceChartedSpace`. -/
noncomputable def sndSliceHomeomorph : h.sndSlice ≃ₜ C :=
  Homeomorph.Set.preimageVal h.subset_fstSlice

theorem sndSliceHomeomorph_def :
    h.sndSliceHomeomorph = Homeomorph.Set.preimageVal h.subset_fstSlice :=
  (rfl)

@[simp]
theorem sndSliceHomeomorph_apply (y : h.sndSlice) :
    h.sndSliceHomeomorph y = ⟨y.val.val, h.mem_sndSlice_iff.1 y.property⟩ :=
  Homeomorph.Set.preimageVal_apply h.subset_fstSlice y

@[simp]
theorem sndSliceHomeomorph_symm_apply (x : C) :
    h.sndSliceHomeomorph.symm x =
      ⟨⟨x, h.subset_fstSlice x.property⟩, h.mem_sndSlice_iff.2 x.property⟩ :=
  Homeomorph.Set.preimageVal_symm_apply h.subset_fstSlice x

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
    have ⟨x, hx⟩ := h.mem_chartDomain_iff.1 (h.mem_fstSlice_iff.1 hy).1
    ⟨h.fstSliceChart x, by simpa using hx, h.isNormalSliceChart_fstSliceChart x⟩

/-! ### The second step -/

/-- The chart `e` of `ν` at `x`, read on the first slice: it sends `y` to `((e y).1.2, (e y).2)`
(`IsNormalCoordinate.sndSliceChart_apply`). -/
noncomputable def sndSliceChart (x : C) : OpenPartialHomeomorph h.fstSlice (F₂ × H₂) :=
  haveI : Nonempty h.fstSlice := ⟨⟨x, h.subset_fstSlice x.property⟩⟩
  (h.isNormalSliceChart_fstSliceChart x).isSliceChart_trans_prodComm.subtypeChart

theorem sndSliceChart_def (x : C) :
    h.sndSliceChart x =
      haveI : Nonempty h.fstSlice := ⟨⟨x, h.subset_fstSlice x.property⟩⟩
      (h.isNormalSliceChart_fstSliceChart x).isSliceChart_trans_prodComm.subtypeChart :=
  (rfl)

@[simp]
theorem sndSliceChart_apply (x : C) (y : h.fstSlice) :
    h.sndSliceChart x y = ((h.chart x y).1.2, (h.chart x y).2) := by
  simp [sndSliceChart]

@[simp]
theorem sndSliceChart_source (x : C) :
    (h.sndSliceChart x).source = Subtype.val ⁻¹' (h.chart x).source := by
  simp [sndSliceChart]

/-- The target of the chart of `ν` at `x`, read on the first slice: the pairs `(u₂, t)` for which
`((0, u₂), t)` lies in the target of the chart of `ν` at `x`. -/
@[simp]
theorem sndSliceChart_target (x : C) :
    (h.sndSliceChart x).target = {p | ((0, p.1), p.2) ∈ (h.chart x).target} := by
  ext p
  simp [sndSliceChart, Homeomorph.coe_prodComm]

/-- On its target, the inverse of the chart of `ν` at `x`, read on the first slice, sends
`(u₂, t)` to the point `e.symm ((0, u₂), t)` of `T`, for the chart `e` of `ν` at `x`. -/
theorem coe_sndSliceChart_symm_apply (x : C) {p : F₂ × H₂}
    (hp : ((0, p.1), p.2) ∈ (h.chart x).target) :
    ((h.sndSliceChart x).symm p : T) = (h.chart x).symm ((0, p.1), p.2) := by
  simp [sndSliceChart, Homeomorph.coe_prodComm, hp]

/-- The chart of `ν` at a point of `C`, read on the first slice, is a normal slice chart of the
second component of `ν` and of the second slice, for the charts of the first slice that the first
step gives. -/
theorem isNormalSliceChart_sndSliceChart (x : C) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    IsNormalSliceChart (𝓘(𝕜, F₂).prod I₂) I₂ (fun y : h.fstSlice ↦ (ν y).2) h.sndSlice
      (h.sndSliceChart x) := by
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
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    IsNormalCoordinate (𝓘(𝕜, F₂).prod I₂) I₂ (fun y : h.fstSlice ↦ (ν y).2) h.sndSlice := by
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
    letI := h.sndSliceChartedSpace
    y ∈ I₂.interior h.sndSlice ↔ ((y : h.fstSlice) : T) ∈ I.interior T := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  rw [sndSliceChartedSpace_def, h.isNormalCoordinate_sndSlice.mem_interior_iff,
    h.isNormalCoordinate_fstSlice.mem_interior_iff]

/-- The inverse of `IsNormalCoordinate.sndSliceHomeomorph`, from `C` onto the second slice,
matches the manifold interiors: that of `C` for its charts `IsNormalCoordinate.chartedSpace`, and
that of the second slice for its charts `IsNormalCoordinate.sndSliceChartedSpace`. -/
theorem sndSliceHomeomorph_symm_mem_interior_iff (x : C) :
    letI := h.chartedSpace
    letI := h.sndSliceChartedSpace
    h.sndSliceHomeomorph.symm x ∈ I₂.interior h.sndSlice ↔ x ∈ I₂.interior C :=
  (h.mem_interior_sndSlice_iff _).trans <| by
    rw [sndSliceHomeomorph_symm_apply, h.mem_interior_iff]

/-- The inverse of `IsNormalCoordinate.sndSliceHomeomorph`, from `C` onto the second slice, pulls
the manifold interior of the second slice, for its charts `IsNormalCoordinate.sndSliceChartedSpace`,
back to that of `C`, for its charts `IsNormalCoordinate.chartedSpace`. -/
theorem sndSliceHomeomorph_symm_preimage_interior :
    letI := h.chartedSpace
    letI := h.sndSliceChartedSpace
    h.sndSliceHomeomorph.symm ⁻¹' I₂.interior h.sndSlice = I₂.interior C :=
  Set.ext h.sndSliceHomeomorph_symm_mem_interior_iff

/-! ### The product charts -/

variable [Nonempty C]

/-- A pair `(u₂, c)`, with the point `c` of `C` carried to the second slice, lies in the source of
the product chart of the chart of `ν` at `x` read on the first slice exactly when `c` is an
interior point of `T` in the source of the chart `e` of `ν` at `x` and `((0, u₂), (e c).2)` lies
in the target of `e`. -/
theorem mem_productChart_sndSliceChart_source_iff (x c : C) (u₂ : F₂) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (u₂, h.sndSliceHomeomorph.symm c) ∈
        (h.isNormalSliceChart_sndSliceChart x).productChart.source ↔
      (c : T) ∈ (h.chart x).source ∩ I.interior T ∧
        ((0, u₂), (h.chart x c).2) ∈ (h.chart x).target := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  refine (h.isNormalSliceChart_sndSliceChart x).mem_productChart_source_iff.trans ?_
  simp only [sndSliceChart_source, mem_inter_iff, mem_preimage,
    h.isNormalCoordinate_fstSlice.mem_interior_iff, sndSliceChart_target, sndSliceChart_apply,
    mem_ofPred_eq, sndSliceHomeomorph_symm_apply]

/-- Where `((0, u₂), (e c).2)` lies in the target of the chart `e` of `ν` at `x`, the product chart
of `e` read on the first slice sends `(u₂, c)`, with `c` carried to the second slice, to the point
`e.symm ((0, u₂), (e c).2)` of `T`. -/
theorem coe_productChart_sndSliceChart_apply (x c : C) {u₂ : F₂}
    (hc : ((0, u₂), (h.chart x c).2) ∈ (h.chart x).target) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    ((h.isNormalSliceChart_sndSliceChart x).productChart
        (u₂, h.sndSliceHomeomorph.symm c) : T) =
      (h.chart x).symm ((0, u₂), (h.chart x c).2) := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  rw [IsNormalSliceChart.productChart_apply, h.coe_sndSliceChart_symm_apply x (by simpa using hc)]
  simp

/-- **The product chart of a slice of a slice.** Where `((0, u₂), (e c).2)` lies in the target of
the chart `e` of `ν` at `x`, the product chart `((u₁, u₂), c) ↦ e.symm ((u₁, u₂), (e c).2)` of `e`
is the product chart of the first step after that of the second: first `(u₂, c)`, with `c`
carried to the second slice, goes to the first slice by the product chart of `e` read there, then
`u₁` moves the result off the first slice by the product chart of `e` followed by the
reassociation. -/
theorem productChart_chart_apply_eq_productChart_fstSliceChart (x c : C) (u₁ : F₁) {u₂ : F₂}
    (hc : ((0, u₂), (h.chart x c).2) ∈ (h.chart x).target) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.isNormalSliceChart_chart x).productChart ((u₁, u₂), c) =
      (h.isNormalSliceChart_fstSliceChart x).productChart
        (u₁, (h.isNormalSliceChart_sndSliceChart x).productChart
          (u₂, h.sndSliceHomeomorph.symm c)) := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  rw [IsNormalSliceChart.productChart_apply, IsNormalSliceChart.productChart_apply,
    h.coe_productChart_sndSliceChart_apply x c hc]
  simp [(h.chart x).right_inv hc]

/-- For a point `((u₁, u₂), c)` of the source of the product chart of the chart `e` of `ν` at `x`
with `((0, u₂), (e c).2)` in the target of `e`, the point that the product chart of the second
step gives from `(u₂, c)`, with `c` carried to the second slice, makes with `u₁` a point of the
source of the product chart of the first step. -/
theorem mem_productChart_fstSliceChart_source (x c : C) {u₁ : F₁}
    {u₂ : F₂} (hc : ((u₁, u₂), c) ∈ (h.isNormalSliceChart_chart x).productChart.source)
    (hc₂ : ((0, u₂), (h.chart x c).2) ∈ (h.chart x).target) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (u₁, (h.isNormalSliceChart_sndSliceChart x).productChart
        (u₂, h.sndSliceHomeomorph.symm c)) ∈
      (h.isNormalSliceChart_fstSliceChart x).productChart.source := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  have he := h.isNormalSliceChart_chart x
  rw [he.mem_productChart_source_iff] at hc
  obtain ⟨⟨hcs, hci⟩, hct⟩ := hc
  have hz := h.coe_productChart_sndSliceChart_apply x c hc₂
  rw [IsNormalSliceChart.mem_productChart_source_iff, hz, fstSliceChart_source,
    fstSliceChart_apply, fstSliceChart_target, mem_ofPred_eq, (h.chart x).right_inv hc₂]
  refine ⟨⟨(h.chart x).map_target hc₂, ?_⟩, hct⟩
  rw [he.mem_interior_iff _ ((h.chart x).map_target hc₂), (h.chart x).right_inv hc₂]
  exact (he.mem_interior_iff _ hcs).1 hci

/-- The open set of the points `((u₁, u₂), c)` of the source of the product chart of the chart of
`ν` at `x` for which `(u₂, c)`, with `c` carried to the second slice, lies in the source of the
product chart of the chart read on the first slice. There the product chart of `x` is that of the
first step after that of the second
(`IsNormalCoordinate.productChart_chart_apply_eq_productChart_fstSliceChart`). -/
noncomputable def productChartSliceSource (x : C) : TopologicalSpace.Opens ((F₁ × F₂) × C) :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  ⟨(h.isNormalSliceChart_chart x).productChart.source ∩
      (fun p ↦ (p.1.2, h.sndSliceHomeomorph.symm p.2)) ⁻¹'
        (h.isNormalSliceChart_sndSliceChart x).productChart.source,
    (h.isNormalSliceChart_chart x).productChart.open_source.inter
      ((h.isNormalSliceChart_sndSliceChart x).productChart.open_source.preimage (by fun_prop))⟩

/-- The points of `IsNormalCoordinate.productChartSliceSource`: those of the source of the product
chart of the chart of `ν` at `x` whose last two coordinates, carried to the second slice, lie in
the source of the product chart of the chart read on the first slice. -/
theorem coe_productChartSliceSource (x : C) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.productChartSliceSource x : Set ((F₁ × F₂) × C)) =
      (h.isNormalSliceChart_chart x).productChart.source ∩
        (fun p ↦ (p.1.2, h.sndSliceHomeomorph.symm p.2)) ⁻¹'
          (h.isNormalSliceChart_sndSliceChart x).productChart.source :=
  (rfl)

/-- A point `((u₁, u₂), c)` lies in `IsNormalCoordinate.productChartSliceSource` exactly when it
lies in the source of the product chart of the chart `e` of `ν` at `x` and `((0, u₂), (e c).2)`
lies in the target of `e`. -/
@[simp]
theorem mem_productChartSliceSource_iff (x : C) (p : (F₁ × F₂) × C) :
    p ∈ h.productChartSliceSource x ↔
      p ∈ (h.isNormalSliceChart_chart x).productChart.source ∧
        ((0, p.1.2), (h.chart x p.2).2) ∈ (h.chart x).target := by
  refine and_congr_right fun hp ↦ ?_
  rw [IsNormalSliceChart.mem_productChart_source_iff] at hp
  exact (h.mem_productChart_sndSliceChart_source_iff x p.2 p.1.2).trans
    (and_iff_right hp.1)

/-- An interior point `x` of `T` in the slice gives the point `((0, 0), x)` of
`IsNormalCoordinate.productChartSliceSource`. -/
theorem mk_zero_mem_productChartSliceSource {x : C} (hx : (x : T) ∈ I.interior T) :
    ((0, 0), x) ∈ h.productChartSliceSource x := by
  have he := h.isNormalSliceChart_chart x
  rw [mem_productChartSliceSource_iff, Prod.mk_zero_zero]
  refine ⟨he.mk_zero_mem_productChart_source_iff.2 ⟨h.mem_chart_source x, hx⟩, ?_⟩
  dsimp only
  rw [he.mk_zero_snd_eq (h.mem_chart_source x) x.property]
  exact (h.chart x).map_source (h.mem_chart_source x)

/-- The open set of the pairs `(u₂, c)` of `F₂ × C` for which `(u₂, c)`, with `c` carried to the
second slice, lies in the source of the product chart of the chart of `ν` at `x` read on the first
slice. -/
noncomputable def sndSliceProductChartSource (x : C) : TopologicalSpace.Opens (F₂ × C) :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  ⟨(fun p ↦ (p.1, h.sndSliceHomeomorph.symm p.2)) ⁻¹'
      (h.isNormalSliceChart_sndSliceChart x).productChart.source,
    (h.isNormalSliceChart_sndSliceChart x).productChart.open_source.preimage (by fun_prop)⟩

/-- The points of `IsNormalCoordinate.sndSliceProductChartSource`: the pairs `(u₂, c)` that, with
`c` carried to the second slice, lie in the source of the product chart of the chart of `ν` at
`x` read on the first slice. -/
theorem coe_sndSliceProductChartSource (x : C) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    (h.sndSliceProductChartSource x : Set (F₂ × C)) =
      (fun p ↦ (p.1, h.sndSliceHomeomorph.symm p.2)) ⁻¹'
        (h.isNormalSliceChart_sndSliceChart x).productChart.source :=
  (rfl)

/-- A pair `(u₂, c)` lies in `IsNormalCoordinate.sndSliceProductChartSource` exactly when
`(u₂, c)`, with `c` carried to the second slice, lies in the source of the product chart of the
chart of `ν` at `x` read on the first slice. -/
theorem mem_sndSliceProductChartSource_iff_mem_productChart_source (x : C) (p : F₂ × C) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    p ∈ h.sndSliceProductChartSource x ↔
      (p.1, h.sndSliceHomeomorph.symm p.2) ∈
        (h.isNormalSliceChart_sndSliceChart x).productChart.source :=
  Iff.rfl

/-- A pair `(u₂, c)` lies in `IsNormalCoordinate.sndSliceProductChartSource` exactly when `c` is an
interior point of `T` in the source of the chart `e` of `ν` at `x` and `((0, u₂), (e c).2)` lies in
the target of `e`. -/
@[simp]
theorem mem_sndSliceProductChartSource_iff (x : C) (p : F₂ × C) :
    p ∈ h.sndSliceProductChartSource x ↔
      (p.2 : T) ∈ (h.chart x).source ∩ I.interior T ∧
        ((0, p.1), (h.chart x p.2).2) ∈ (h.chart x).target :=
  h.mem_productChart_sndSliceChart_source_iff x p.2 p.1

/-- An interior point `x` of `T` in the slice gives the point `(0, x)` of
`IsNormalCoordinate.sndSliceProductChartSource`. -/
theorem mk_zero_mem_sndSliceProductChartSource {x : C} (hx : (x : T) ∈ I.interior T) :
    ((0 : F₂), x) ∈ h.sndSliceProductChartSource x :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  (h.isNormalSliceChart_sndSliceChart x).mk_zero_mem_productChart_source_iff.2
    ⟨by simpa using h.mem_chart_source x,
      (h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 (by simpa using hx)⟩

/-- For a point `((u₁, u₂), c)` of `IsNormalCoordinate.productChartSliceSource`, the pair
`(u₂, c)` lies in `IsNormalCoordinate.sndSliceProductChartSource`. -/
theorem mk_mem_sndSliceProductChartSource_of_mem_productChartSliceSource (x : C)
    {p : (F₁ × F₂) × C} (hp : p ∈ h.productChartSliceSource x) :
    (p.1.2, p.2) ∈ h.sndSliceProductChartSource x := by
  obtain ⟨h1, h2⟩ := (h.mem_productChartSliceSource_iff x p).1 hp
  rw [IsNormalSliceChart.mem_productChart_source_iff] at h1
  exact (h.mem_sndSliceProductChartSource_iff x _).2 ⟨h1.1, h2⟩

/-- The product chart of the chart of `ν` at `x` read on the first slice, as a map from
`IsNormalCoordinate.sndSliceProductChartSource` to the first slice: it sends `(u₂, c)` to the image
of `(u₂, c)`, with `c` carried to the second slice. -/
noncomputable def sndSliceProductChartMap (x : C) :
    C(h.sndSliceProductChartSource x, h.fstSlice) :=
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  ⟨fun p ↦ (h.isNormalSliceChart_sndSliceChart x).productChart
      ((p : F₂ × C).1, h.sndSliceHomeomorph.symm (p : F₂ × C).2),
    (h.isNormalSliceChart_sndSliceChart x).productChart.continuousOn.comp_continuous
      (by fun_prop) fun p ↦ p.property⟩

@[simp]
theorem sndSliceProductChartMap_apply (x : C) (p : h.sndSliceProductChartSource x) :
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    h.sndSliceProductChartMap x p = (h.isNormalSliceChart_sndSliceChart x).productChart
      ((p : F₂ × C).1, h.sndSliceHomeomorph.symm (p : F₂ × C).2) :=
  (rfl)

/-- `IsNormalCoordinate.sndSliceProductChartMap` sends no point but `(0, x)` to `x`. -/
theorem sndSliceProductChartMap_preimage_singleton {x : C} (hx : (x : T) ∈ I.interior T) :
    h.sndSliceProductChartMap x ⁻¹' {⟨x, h.subset_fstSlice x.property⟩} ⊆
      {⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hx⟩} := by
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  intro p hp
  have hp := mem_singleton_iff.1 (mem_preimage.1 hp)
  have h0 := h.mk_zero_mem_sndSliceProductChartSource hx
  -- the product chart of the second step sends `(0, x)` to `x`, and is injective on its source
  have hx0 : (h.isNormalSliceChart_sndSliceChart x).productChart
      ((0 : F₂), h.sndSliceHomeomorph.symm x) =
        ⟨x, h.subset_fstSlice x.property⟩ :=
    (h.isNormalSliceChart_sndSliceChart x).productChart_apply_zero
      (d := h.sndSliceHomeomorph.symm x) (by
      simpa using h.mem_chart_source x) |>.trans (Subtype.ext (by simp))
  have hinj := (h.isNormalSliceChart_sndSliceChart x).productChart.injOn p.property h0
    (hp.trans hx0.symm)
  have h1 : (p : F₂ × C).1 = 0 := congrArg Prod.fst hinj
  have h2 := h.sndSliceHomeomorph.symm.injective (congrArg Prod.snd hinj)
  exact mem_singleton_iff.2 (Subtype.ext (Prod.ext h1 h2))

end IsNormalCoordinate

end SymplecticGeometry

end
