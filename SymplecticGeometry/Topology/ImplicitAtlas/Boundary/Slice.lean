/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.ChartOrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.HalfSpaceBoundary

/-!
# The slices of the boundary atlas inside those of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `𝒜'` its boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`,
Pardon, Definition 3.2.3), and `I ⊆ J`. The slice `C = Z_IJ ⊆ X_J^reg` over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice`) is cut out by the normal coordinate
`s_(J∖I)` (`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). This file
compares it, and the part `W_IJ` of the regular zero set `Z_J` that lies in it, with the
corresponding sets of `𝒜'`, through the inclusions `j_J` of the regular loci and of the regular
zero sets of `𝒜'` into those of `𝒜` (`regLocusBoundaryAtlasInclusion`,
`regZeroSetBoundaryAtlasInclusion`).

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_boundaryAtlas`: the slice of `𝒜'` is the
  preimage of `C` under `j_J`; read through `regLocusBoundaryHomeomorph`, it is the boundary
  slice `{x : ∂X_J^reg | ↑x ∈ C}`
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryHomeomorph_preimage_regLocusSlice`).
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_boundary_regLocusSlice`: where
  `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, and so also at `J`
  (`halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset`, from `regLocusDim_mono`), the
  restriction of `s_(J∖I)` to `∂X_J^reg`
  is a normal coordinate of that boundary slice, for the models on the kernels of the
  functionals; this is the hypothesis `hb` of
  `IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap` (in the
  namespace `SymplecticGeometry`).
  It is `SymplecticGeometry.IsNormalCoordinate.boundary` applied to
  `isNormalCoordinate_regLocusSlice`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion`: the inclusion of the
  slice of `𝒜'` into `C`, a topological embedding, which commutes with the footprint maps
  (`regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion`).
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetSlice_boundaryAtlas` and
  `TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceBoundaryAtlasInclusion`: the same for the
  parts `W_IJ` of the regular zero sets, compatibly with `regZeroSetSliceInclusion`
  (`regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion`) and with
  `regZeroSetSliceFootprint`
  (`regZeroSetSliceFootprint_comp_regZeroSetSliceBoundaryAtlasInclusion`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and 3.2.3, and Section 4.1.
-/

public section

open Set Topology

open scoped Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The dimension of the regular locus grows with the set of indices: for `I ⊆ J`,
`regLocusDim I ≤ regLocusDim J`. -/
theorem regLocusDim_mono {I J : Finset A} (h : I ⊆ J) : 𝒜.regLocusDim I ≤ 𝒜.regLocusDim J := by
  rw [regLocusDim_def, regLocusDim_def]
  exact Int.toNat_le_toNat ((add_le_add_iff_left d).2
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Int.natCast_nonneg _))

/-- For `I ⊆ J`, if `halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, so is
`halfSpaceFunctionalOrZero (regLocusDim J)` (`regLocusDim_mono`). -/
theorem halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_ne_zero_iff] at hf ⊢
  have := 𝒜.regLocusDim_mono h
  omega

/-- The footprint maps of the boundary atlas, seen as an implicit atlas with empty boundary, are
the restrictions of those of `𝒜` (`coe_footprintMap_boundaryAtlas`). -/
theorem coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas {I J : Finset A} (h : I ⊆ J)
    (y : kuranishiZeroSet 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintMap h y : T I) =
      𝒜.footprintMap h ⟨y.val, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (by
        simpa only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] using y.property)⟩ := by
  -- `rw` cannot rewrite the core of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` under the
  -- dependent pair, so the claim is proved for any core equal to that of `𝒜.boundaryAtlas`
  have key : ∀ (c : type_of% 𝒜.boundaryAtlas.toCore) (hc : c = 𝒜.boundaryAtlas.toCore)
      (y : kuranishiZeroSet c.kuranishi I J),
      (c.footprintMap h y : T I) =
        𝒜.footprintMap h ⟨y.val, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (hc ▸ y.property)⟩ := by
    rintro c rfl y
    rw [coe_footprintMap_boundaryAtlas]
  exact key _ (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary _) y

/-! ### The slices of the regular loci -/

/-- A point `y` of the regular locus of the boundary atlas at `J` lies in its slice over the
regular locus at `I ⊆ J` exactly when `j_J y` lies in the slice `regLocusSlice h` of `𝒜`. -/
theorem mem_regLocusSlice_boundaryAtlas_iff {I J : Finset A} {h : I ⊆ J}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J} :
    y ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h ↔
      𝒜.regLocusBoundaryAtlasInclusion J y ∈ 𝒜.regLocusSlice h := by
  have e : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I =
      Subtype.val ⁻¹' 𝒜.regLocus I := by
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary, regLocus_boundaryAtlas]
  rw [mem_regLocusSlice, mem_regLocusSlice]
  simp only [coe_regLocusBoundaryAtlasInclusion_apply]
  constructor
  · rintro ⟨hy, hreg⟩
    refine ⟨𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (by
      simpa only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] using hy), ?_⟩
    rw [e, mem_preimage, coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas] at hreg
    exact hreg
  · rintro ⟨hy, hreg⟩
    refine ⟨by simpa only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] using
      𝒜.mem_kuranishiZeroSet_boundaryAtlas.2 hy, ?_⟩
    rw [e, mem_preimage, coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas]
    exact hreg

/-- **The slice of the boundary atlas.** For `I ⊆ J`, the slice of the regular locus of the
boundary atlas at `J` over that at `I` is the preimage under `j_J` of the slice
`regLocusSlice h ⊆ X_J^reg` of `𝒜`. -/
theorem regLocusSlice_boundaryAtlas {I J : Finset A} (h : I ⊆ J) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h =
      𝒜.regLocusBoundaryAtlasInclusion J ⁻¹' 𝒜.regLocusSlice h :=
  Set.ext fun _ ↦ 𝒜.mem_regLocusSlice_boundaryAtlas_iff

/-- **The slice of the boundary atlas is the boundary slice.** For `I ⊆ J`, where
`halfSpaceFunctionalOrZero (regLocusDim J)` is nonzero, the homeomorphism
`regLocusBoundaryHomeomorph J` pulls the slice of the boundary atlas back to the boundary slice
`{x : ∂X_J^reg | ↑x ∈ regLocusSlice h}`. -/
theorem regLocusBoundaryHomeomorph_preimage_regLocusSlice {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    𝒜.regLocusBoundaryHomeomorph J hf ⁻¹'
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h =
      {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h} := by
  ext x
  rw [mem_preimage, mem_regLocusSlice_boundaryAtlas_iff,
    regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]
  -- what is left is membership in a set-builder set, true by definition
  exact Iff.rfl

/-- **The normal coordinate of the boundary slice.** For `I ⊆ J`, where
`halfSpaceFunctionalOrZero (regLocusDim I)` and `halfSpaceFunctionalOrZero (regLocusDim J)` are
nonzero, the restriction of `s_(J∖I)` to the manifold boundary `∂X_J^reg`, charted on the kernel of
`halfSpaceFunctionalOrZero (regLocusDim J)`, is a normal coordinate of the boundary slice
`{x : ∂X_J^reg | ↑x ∈ regLocusSlice h}`, for the models on the kernels of the two functionals. By
`regLocusBoundaryHomeomorph_preimage_regLocusSlice`, that boundary slice is the slice of the
boundary atlas. -/
theorem isNormalCoordinate_boundary_regLocusSlice {I J : Finset A} (h : I ⊆ J)
    (hfI : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (hfJ : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    IsNormalCoordinate
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
      (fun x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
          hfJ).boundary (𝒜.regLocus J) ↦ kuranishiSdiff 𝒜.kuranishi I J (x : 𝒜.regLocus J))
      {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners hfJ).boundary
        (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h} := by
  let := 𝒜.regLocusChartedSpace J
  have hC := 𝒜.isNormalCoordinate_regLocusSlice h
  rw [← halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hfJ,
    ← halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hfI] at hC
  exact hC.boundary

/-- **The inclusion of the slices.** For `I ⊆ J`, the inclusion `j_J`, restricted to the slice of
the boundary atlas, as a continuous map into the slice `regLocusSlice h ⊆ X_J^reg` of `𝒜`
(`mem_regLocusSlice_boundaryAtlas_iff`). -/
def regLocusSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h, 𝒜.regLocusSlice h) where
  toFun y := ⟨𝒜.regLocusBoundaryAtlasInclusion J y,
    𝒜.mem_regLocusSlice_boundaryAtlas_iff.1 y.property⟩
  continuous_toFun := ((𝒜.regLocusBoundaryAtlasInclusion J).continuous.comp
    continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regLocusSliceBoundaryAtlasInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    (𝒜.regLocusSliceBoundaryAtlasInclusion h y : 𝒜.regLocus J) =
      𝒜.regLocusBoundaryAtlasInclusion J y :=
  (rfl)

/-- The inclusion of the slice of the boundary atlas into that of `𝒜` is a topological
embedding, as `j_J` is (`isEmbedding_regLocusBoundaryAtlasInclusion`). -/
theorem isEmbedding_regLocusSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    IsEmbedding (𝒜.regLocusSliceBoundaryAtlasInclusion h) :=
  ((𝒜.isEmbedding_regLocusBoundaryAtlasInclusion J).comp IsEmbedding.subtypeVal).codRestrict _
    fun y ↦ 𝒜.mem_regLocusSlice_boundaryAtlas_iff.1 y.property

/-- The range of the inclusion of the slice of the boundary atlas into the slice of `𝒜` is the
set of points of the slice that lie in the range of `j_J`. -/
theorem range_regLocusSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    range (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      Subtype.val ⁻¹' range (𝒜.regLocusBoundaryAtlasInclusion J) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    have hy' : y ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h :=
      𝒜.mem_regLocusSlice_boundaryAtlas_iff.2 (hy ▸ x.property)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

/-- Where `halfSpaceFunctionalOrZero (regLocusDim J)` is nonzero, the inclusion of the slices
sends the point of the slice of the boundary atlas given by `regLocusBoundaryHomeomorph J` at a
point `x` of the boundary slice to `x` (`regLocusBoundaryHomeomorph_preimage_regLocusSlice`). -/
theorem coe_regLocusSliceBoundaryAtlasInclusion_mk_regLocusBoundaryHomeomorph {I J : Finset A}
    (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace J
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus J))
    (hx : 𝒜.regLocusBoundaryHomeomorph J hf x ∈
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    (𝒜.regLocusSliceBoundaryAtlasInclusion h ⟨_, hx⟩ : 𝒜.regLocus J) = x := by
  rw [coe_regLocusSliceBoundaryAtlasInclusion_apply,
    regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]

/-- **The footprint maps of the slices agree.** For `I ⊆ J`, the footprint map `ψ_IJ` of the
slice of the boundary atlas, followed by `j_I`, is the inclusion of the slices followed by the
footprint map `regLocusSliceFootprint h` of `𝒜`. -/
theorem regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    (𝒜.regLocusSliceFootprint h).comp (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      (𝒜.regLocusBoundaryAtlasInclusion I).comp
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h) := by
  ext y
  simp only [ContinuousMap.comp_apply, coe_regLocusSliceFootprint_apply,
    coe_regLocusBoundaryAtlasInclusion_apply, coe_regLocusSliceBoundaryAtlasInclusion_apply]
  rw [coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas]

/-! ### The slices of the regular zero sets -/

section RegZeroSet

-- the inclusions of the regular zero sets of `ChartOrientationSheaf.lean` take `X` in `Type w`
variable {X : Type w} [TopologicalSpace X] {bd : Set X}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point `z` of the regular zero set of the boundary atlas at `J` lies in its part over the
regular locus at `I ⊆ J` exactly when its image under the inclusion
`regZeroSetBoundaryAtlasInclusion J` lies in the part `regZeroSetSlice h` of `𝒜`. -/
theorem mem_regZeroSetSlice_boundaryAtlas_iff {I J : Finset A} {h : I ⊆ J}
    {z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSet J} :
    z ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h ↔
      𝒜.regZeroSetBoundaryAtlasInclusion J z ∈ 𝒜.regZeroSetSlice h := by
  rw [mem_regZeroSetSlice, mem_regZeroSetSlice, mem_regLocusSlice_boundaryAtlas_iff,
    coe_regZeroSetBoundaryAtlasInclusion_apply]

/-- **The part `W_IJ` of the boundary atlas.** For `I ⊆ J`, the part of the regular zero set of
the boundary atlas at `J` over its regular locus at `I` is the preimage, under the inclusion
`regZeroSetBoundaryAtlasInclusion J`, of the part `regZeroSetSlice h` of `𝒜`. -/
theorem regZeroSetSlice_boundaryAtlas {I J : Finset A} (h : I ⊆ J) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h =
      𝒜.regZeroSetBoundaryAtlasInclusion J ⁻¹' 𝒜.regZeroSetSlice h :=
  Set.ext fun _ ↦ 𝒜.mem_regZeroSetSlice_boundaryAtlas_iff

/-- **The inclusion of the parts `W_IJ`.** For `I ⊆ J`, the inclusion
`regZeroSetBoundaryAtlasInclusion J`, restricted to the part of the regular zero set of the
boundary atlas over its regular locus at `I`, as a continuous map into the part
`regZeroSetSlice h` of `𝒜` (`mem_regZeroSetSlice_boundaryAtlas_iff`). -/
def regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h, 𝒜.regZeroSetSlice h) where
  toFun z := ⟨𝒜.regZeroSetBoundaryAtlasInclusion J z,
    𝒜.mem_regZeroSetSlice_boundaryAtlas_iff.1 z.property⟩
  continuous_toFun := ((𝒜.regZeroSetBoundaryAtlasInclusion J).continuous.comp
    continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regZeroSetSliceBoundaryAtlasInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceBoundaryAtlasInclusion h z : 𝒜.regZeroSet J) =
      𝒜.regZeroSetBoundaryAtlasInclusion J z :=
  (rfl)

/-- The inclusion of the parts `W_IJ` is a topological embedding, as
`regZeroSetBoundaryAtlasInclusion J` is (`isEmbedding_regZeroSetBoundaryAtlasInclusion`). -/
theorem isEmbedding_regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    IsEmbedding (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) :=
  ((𝒜.isEmbedding_regZeroSetBoundaryAtlasInclusion J).comp IsEmbedding.subtypeVal).codRestrict _
    fun z ↦ 𝒜.mem_regZeroSetSlice_boundaryAtlas_iff.1 z.property

/-- The inclusions of the parts `W_IJ` and of the slices commute with the inclusions
`regZeroSetSliceInclusion h` of the parts `W_IJ` into the slices. -/
theorem regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    (𝒜.regZeroSetSliceInclusion h).comp (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) =
      (𝒜.regLocusSliceBoundaryAtlasInclusion h).comp
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceInclusion h) := by
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, coe_regZeroSetSliceInclusion_apply,
    coe_regLocusSliceBoundaryAtlasInclusion_apply, coe_regZeroSetSliceBoundaryAtlasInclusion_apply,
    coe_regZeroSetBoundaryAtlasInclusion_apply]

/-- **The footprint maps of the parts `W_IJ` agree.** For `I ⊆ J`, the footprint map
`regZeroSetSliceFootprint h` of the boundary atlas, followed by the inclusion
`regZeroSetBoundaryAtlasInclusion I`, is the inclusion of the parts `W_IJ` followed by the
footprint map `regZeroSetSliceFootprint h` of `𝒜`. -/
theorem regZeroSetSliceFootprint_comp_regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) :
    (𝒜.regZeroSetSliceFootprint h).comp (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) =
      (𝒜.regZeroSetBoundaryAtlasInclusion I).comp
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceFootprint h) := by
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, coe_regZeroSetSliceFootprint_apply,
    coe_regZeroSetBoundaryAtlasInclusion_apply]
  rw [← ContinuousMap.comp_apply (𝒜.regZeroSetSliceInclusion h),
    regZeroSetSliceInclusion_comp_regZeroSetSliceBoundaryAtlasInclusion,
    ContinuousMap.comp_apply, ← ContinuousMap.comp_apply (𝒜.regLocusSliceFootprint h),
    regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion, ContinuousMap.comp_apply]

end RegZeroSet

end TauCeti.ImplicitAtlasWithBoundary

end
