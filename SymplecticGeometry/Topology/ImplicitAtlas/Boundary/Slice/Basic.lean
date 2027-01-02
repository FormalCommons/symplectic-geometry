/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate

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
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryHomeomorph_preimage_regLocusSlice`). Where
  `regLocusDim I = 0` it is empty
  (`TauCeti.ImplicitAtlasWithBoundary.isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion`: the inclusion of the
  slice of `𝒜'` into `C`, a topological embedding, which commutes with the footprint maps
  (`regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion`).
  It intertwines the actions of `Γ_J` on the two slices
  (`regLocusSliceBoundaryAtlasInclusion_regLocusAct`), as `j_J` does
  (`regLocusBoundaryAtlasInclusion_act`). For `I ⊆ J ⊆ K`, the footprint map
  `regLocusSliceFootprintRestrict` maps its range in the slice over `X_I^reg` in `X_K^reg` into
  its range in that in `X_J^reg`
  (`mapsTo_regLocusSliceFootprintRestrict_range_regLocusSliceBoundaryAtlasInclusion`).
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

/-- The footprint maps of the boundary atlas, seen as an implicit atlas with empty boundary, are
the restrictions of those of `𝒜` (`coe_footprintMap_boundaryAtlas`). -/
theorem coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas {I J : Finset A} (h : I ⊆ J)
    (y : kuranishiZeroSet 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J) :
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprintMap h y : T I) =
      𝒜.footprintMap h ⟨y.val, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (by
        simpa only [ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary] using y.property)⟩ := by
  rw [ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary, coe_footprintMap_boundaryAtlas]

/-! ### The slices of the regular loci -/

/-- A point `y` of the regular locus of the boundary atlas at `J` lies in its slice over the
regular locus at `I ⊆ J` exactly when `j_J y` lies in the slice `regLocusSlice h` of `𝒜`. -/
theorem mem_regLocusSlice_boundaryAtlas_iff {I J : Finset A} {h : I ⊆ J}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J} :
    y ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h ↔
      𝒜.regLocusBoundaryAtlasInclusion J y ∈ 𝒜.regLocusSlice h := by
  rw [mem_regLocusSlice, mem_regLocusSlice]
  simp only [coe_regLocusBoundaryAtlasInclusion_apply]
  constructor
  · rintro ⟨hy, hreg⟩
    refine ⟨𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 (by
      simpa only [ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary] using hy), ?_⟩
    rwa [regLocus_toImplicitAtlasWithBoundary_boundaryAtlas, mem_preimage,
      coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas] at hreg
  · rintro ⟨hy, hreg⟩
    refine ⟨by simpa only [ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary] using
      𝒜.mem_kuranishiZeroSet_boundaryAtlas.2 hy, ?_⟩
    rwa [regLocus_toImplicitAtlasWithBoundary_boundaryAtlas, mem_preimage,
      coe_footprintMap_toImplicitAtlasWithBoundary_boundaryAtlas]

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

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, the slice of the boundary atlas over its
regular locus at `I` is empty, as that regular locus is
(`isEmpty_regLocus_boundaryAtlas_of_eq_zero`) and the footprint map of the slice lands in it. -/
theorem isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    IsEmpty (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :=
  have := 𝒜.isEmpty_regLocus_boundaryAtlas_of_eq_zero I hf
  Function.isEmpty (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)

/-- **The inclusion of the slices.** For `I ⊆ J`, the inclusion `j_J`, restricted to the slice of
the boundary atlas, as a continuous map into the slice `regLocusSlice h ⊆ X_J^reg` of `𝒜`
(`mem_regLocusSlice_boundaryAtlas_iff`). -/
noncomputable def regLocusSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h, 𝒜.regLocusSlice h) :=
  (𝒜.regLocusBoundaryAtlasInclusion J).restrictMapsTo
    (mapsTo_iff_subset_preimage.2 (𝒜.regLocusSlice_boundaryAtlas h).subset)

/-- The inclusion of the slices is the restriction `ContinuousMap.restrictMapsTo` of `j_J`. -/
theorem regLocusSliceBoundaryAtlasInclusion_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSliceBoundaryAtlasInclusion h =
      (𝒜.regLocusBoundaryAtlasInclusion J).restrictMapsTo
        (mapsTo_iff_subset_preimage.2 (𝒜.regLocusSlice_boundaryAtlas h).subset) :=
  (rfl)

@[simp]
theorem coe_regLocusSliceBoundaryAtlasInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    (𝒜.regLocusSliceBoundaryAtlasInclusion h y : 𝒜.regLocus J) =
      𝒜.regLocusBoundaryAtlasInclusion J y := by
  rw [regLocusSliceBoundaryAtlasInclusion_def, ContinuousMap.coe_restrictMapsTo_apply]

/-- The inclusion of the slice of the boundary atlas into that of `𝒜` is a topological
embedding, as `j_J` is (`isEmbedding_regLocusBoundaryAtlasInclusion`). -/
theorem isEmbedding_regLocusSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    IsEmbedding (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
  rw [regLocusSliceBoundaryAtlasInclusion_def]
  exact ContinuousMap.isEmbedding_restrictMapsTo
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion J) _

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

/-- The action of `h ∈ Γ_J` on the slice `Y_IJ` maps its boundary `∂Y_IJ`, the range of
`regLocusSliceBoundaryAtlasInclusion`, into itself, as the action of `Γ_J` on `X_J` keeps
`∂X_J`. -/
theorem mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion {I J : Finset A}
    (hIJ : I ⊆ J) (h : (α : J) → Γ α) :
    MapsTo ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
        h).toContinuousMap
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) := by
  intro y hy
  rw [range_regLocusSliceBoundaryAtlasInclusion, mem_preimage,
    range_regLocusBoundaryAtlasInclusion, mem_ofPred_eq] at hy ⊢
  rw [Homeomorph.coe_toContinuousMap, MonoidHom.restrictHomeomorph_apply_coe,
    𝒜.coe_regLocusAct_apply]
  exact 𝒜.act_mem_boundary J h _ hy

/-- **The inclusion of the slices is equivariant**: for `h ∈ Γ_J`, it intertwines the action of
`h` on the slice of the boundary atlas with its action on the slice `Y_IJ` of `𝒜`, both the
restrictions of the actions on the regular loci, as `j_J` does
(`regLocusBoundaryAtlasInclusion_act`). -/
theorem regLocusSliceBoundaryAtlasInclusion_regLocusAct {I J : Finset A} (hIJ : I ⊆ J)
    (h : (α : J) → Γ α) (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    𝒜.regLocusSliceBoundaryAtlasInclusion hIJ
        ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct J).restrictHomeomorph _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regLocusSlice hIJ) h y) =
      (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) h
        (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ y) := by
  have := TopCat.restrictAction_comp_apply_of_comm (Y' := TopCat.of (𝒜.regLocus J))
    (π := MonoidHom.id _) (p := TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion J))
    (q := TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
    (𝒜.regLocusBoundaryAtlasInclusion_act J)
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regLocusSlice hIJ)
    (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) rfl h y
  rwa [TopCat.restrictAction_def, TopCat.restrictAction_def, MonoidHom.comp_id,
    CategoryTheory.ConcreteCategory.hom_ofHom] at this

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

/-- For `I ⊆ J ⊆ K`, the footprint map `regLocusSliceFootprintRestrict hIJ hJK` from the slice over
`X_I^reg` in `X_K^reg` to that in `X_J^reg` maps the points of the first that lie in the range of
`regLocusSliceBoundaryAtlasInclusion` to points of the second in its range: `ψ_JK` keeps the
boundary (`footprintMap_mem_boundary_iff`). -/
theorem mapsTo_regLocusSliceFootprintRestrict_range_regLocusSliceBoundaryAtlasInclusion
    {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    MapsTo (𝒜.regLocusSliceFootprintRestrict hIJ hJK)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion (hIJ.trans hJK)))
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) := by
  rintro _ ⟨x, rfl⟩
  rw [range_regLocusSliceBoundaryAtlasInclusion, mem_preimage,
    range_regLocusBoundaryAtlasInclusion, mem_ofPred_eq]
  simp only [coe_regLocusSliceFootprintRestrict_apply, coe_regLocusSliceFootprint_apply,
    𝒜.footprintMap_mem_boundary_iff, coe_regLocusSliceBoundaryAtlasInclusion_apply,
    coe_regLocusBoundaryAtlasInclusion_apply]
  exact (x.val : 𝒜.boundary K).property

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

-- the inclusions of the regular zero sets of `Chart/OrientationSheaf.lean` take `X` in `Type w`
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

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, the part `W_IJ` of the regular zero set
of the boundary atlas over its regular locus at `I` is empty, as its slice is
(`isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero`). -/
theorem isEmpty_regZeroSetSlice_boundaryAtlas_of_eq_zero {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    IsEmpty (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h) :=
  have := 𝒜.isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero h hf
  Function.isEmpty (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceInclusion h)

/-- **The inclusion of the parts `W_IJ`.** For `I ⊆ J`, the inclusion
`regZeroSetBoundaryAtlasInclusion J`, restricted to the part of the regular zero set of the
boundary atlas over its regular locus at `I`, as a continuous map into the part
`regZeroSetSlice h` of `𝒜` (`mem_regZeroSetSlice_boundaryAtlas_iff`). -/
noncomputable def regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h, 𝒜.regZeroSetSlice h) :=
  (𝒜.regZeroSetBoundaryAtlasInclusion J).restrictMapsTo
    (mapsTo_iff_subset_preimage.2 (𝒜.regZeroSetSlice_boundaryAtlas h).subset)

/-- The inclusion of the parts `W_IJ` is the restriction `ContinuousMap.restrictMapsTo` of
`regZeroSetBoundaryAtlasInclusion J`. -/
theorem regZeroSetSliceBoundaryAtlasInclusion_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetSliceBoundaryAtlasInclusion h =
      (𝒜.regZeroSetBoundaryAtlasInclusion J).restrictMapsTo
        (mapsTo_iff_subset_preimage.2 (𝒜.regZeroSetSlice_boundaryAtlas h).subset) :=
  (rfl)

@[simp]
theorem coe_regZeroSetSliceBoundaryAtlasInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice h) :
    (𝒜.regZeroSetSliceBoundaryAtlasInclusion h z : 𝒜.regZeroSet J) =
      𝒜.regZeroSetBoundaryAtlasInclusion J z := by
  rw [regZeroSetSliceBoundaryAtlasInclusion_def, ContinuousMap.coe_restrictMapsTo_apply]

/-- The inclusion of the parts `W_IJ` is a topological embedding, as
`regZeroSetBoundaryAtlasInclusion J` is (`isEmbedding_regZeroSetBoundaryAtlasInclusion`). -/
theorem isEmbedding_regZeroSetSliceBoundaryAtlasInclusion {I J : Finset A} (h : I ⊆ J) :
    IsEmbedding (𝒜.regZeroSetSliceBoundaryAtlasInclusion h) := by
  rw [regZeroSetSliceBoundaryAtlasInclusion_def]
  exact ContinuousMap.isEmbedding_restrictMapsTo
    (𝒜.isEmbedding_regZeroSetBoundaryAtlasInclusion J) _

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
