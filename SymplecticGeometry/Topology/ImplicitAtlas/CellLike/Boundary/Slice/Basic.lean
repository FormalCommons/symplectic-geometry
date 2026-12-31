/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Basic

/-!
# The slices of the closed strata of the boundary stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`,
`𝒜' = 𝒜.boundaryAtlas` its boundary atlas and `σ' = σ.boundaryStratification` the stratification
of `𝒜'` by the boundary faces `∂S`. For `h : I ⊆ J` write `C = Z_IJ` for the slice
`𝒜.regLocusSlice h ⊆ X_J^reg` and `C'` for the slice of `𝒜'`. For a boundary face `s`, this file
compares the parts of the slices in the closed strata of `s`, `Y'_J ↓∩ C'` for `σ'` and
`Y_J^s ↓∩ C` for `σ`, which the slice comparisons of the closed strata live on.

* `boundaryRegStratumSliceHomeomorph h s`: the homeomorphism `Y'_J ↓∩ C' ≃ₜ Y_J^s ↓∩ C`, the
  restriction of `boundaryRegStratumIicHomeomorph J s`. On the points of the slices it is the
  inclusion `regLocusSliceBoundaryAtlasInclusion h` of the slices
  (`regStratumIicSliceInclusion_boundaryRegStratumSliceHomeomorph`).
* Three commutative squares in `TopCat`, in the form that `TopCat.Sheaf.pullbackCompIsoOfComm`
  takes, which relate it to the maps out of the slices of the closed strata:
  - `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph`: with the inclusions into the closed
    strata and `boundaryRegStratumIicHomeomorph J s`;
  - `ofHom_regStratumIicSliceInclusion_comp_regLocusSliceBoundaryAtlasInclusion`: with the
    inclusions into the slices `C'`, `C` and `regLocusSliceBoundaryAtlasInclusion h`;
  - `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`: with the footprint
    maps `regLocusSliceInterFootprint` of `𝒜'` and of `𝒜` into the closed strata at `I` and
    `boundaryRegStratumIicHomeomorph I s`.

* `boundaryRegStratumIic_preimage_regLocusSlice`: `Y'_J ↓∩ C'` is the preimage of `Y_J^s ↓∩ C`
  under `boundaryRegStratumIicHomeomorph J s`; the homeomorphism above is its restriction.
* `isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice`: the normal
  coordinate `ν` of `isNormalCoordinate_regStratumSlice h s`, composed with
  `boundaryRegStratumIicHomeomorph J s`, is a normal coordinate of that preimage; by
  `kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp`, this composite is the normal coordinate
  of the boundary stratification.

These follow `restrictRegStratumSliceHomeomorph` and its squares
(`CellLike/Restrict/Basic.lean`), which do the same for the restricted stratification.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open Set Set.Notation SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  {I J : Finset A} (h : I ⊆ J) (s : bdS)

/-- The part of the slice of the boundary atlas in the closed stratum of `s` of the boundary
stratification is the preimage, under `boundaryRegStratumIicHomeomorph J s`, of the part
`Y_J^s ↓∩ C_IJ` of the slice of `𝒜` in the closed stratum `Y_J^s` of `σ`. -/
theorem boundaryRegStratumIic_preimage_regLocusSlice :
    σ.boundaryStratification.regStratumIic J s ↓∩
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h =
      σ.boundaryRegStratumIicHomeomorph J s ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) := by
  ext y
  rw [mem_preimage, mem_preimage, mem_preimage, coe_boundaryRegStratumIicHomeomorph_apply]
  exact 𝒜.mem_regLocusSlice_boundaryAtlas_iff

/-- **The slices of the closed strata of the boundary stratification.** For `I ⊆ J` and a
boundary face `s`, the part of the slice of the boundary atlas over its regular locus at `I` in
the closed stratum of `s` of the boundary stratification is homeomorphic to the part
`Y_J^s ↓∩ C_IJ` of the slice of `𝒜` in the closed stratum `Y_J^s` of `σ`. It is the restriction
of `boundaryRegStratumIicHomeomorph J s`, since a point of the regular locus of the boundary atlas
lies in its slice exactly when its image in `X_J^reg` lies in `C_IJ`
(`boundaryRegStratumIic_preimage_regLocusSlice`). -/
def boundaryRegStratumSliceHomeomorph :
    σ.boundaryStratification.regStratumIic J s ↓∩
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h ≃ₜ
      σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h :=
  (σ.boundaryRegStratumIicHomeomorph J s).subtype fun _ ↦
    Set.ext_iff.1 (σ.boundaryRegStratumIic_preimage_regLocusSlice h s) _

/-- `boundaryRegStratumSliceHomeomorph` is compatible with the inclusions of the slices in the
closed strata: followed by the inclusion of `Y_J^s ↓∩ C_IJ` in `Y_J^s`, it is
`boundaryRegStratumIicHomeomorph J s` after the inclusion of the slice of the boundary
stratification. -/
@[simp]
theorem coe_boundaryRegStratumSliceHomeomorph_apply
    (y : σ.boundaryStratification.regStratumIic J s ↓∩
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    (σ.boundaryRegStratumSliceHomeomorph h s y : σ.regStratumIic J s) =
      σ.boundaryRegStratumIicHomeomorph J s y :=
  (rfl)

/-- The inverse of `boundaryRegStratumSliceHomeomorph`, followed by the inclusion of the slice of
the boundary stratification in its closed stratum, is the inverse of
`boundaryRegStratumIicHomeomorph J s` after the inclusion of `Y_J^s ↓∩ C_IJ` in `Y_J^s`. -/
@[simp]
theorem coe_boundaryRegStratumSliceHomeomorph_symm_apply
    (z : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.boundaryRegStratumSliceHomeomorph h s).symm z :
        σ.boundaryStratification.regStratumIic J s) =
      (σ.boundaryRegStratumIicHomeomorph J s).symm z :=
  (rfl)

/-- On the points of the slices, `boundaryRegStratumSliceHomeomorph` is the inclusion
`regLocusSliceBoundaryAtlasInclusion h` of the slice of the boundary atlas in `C_IJ`: followed by
the inclusion of `Y_J^s ↓∩ C_IJ` in `C_IJ`, it is that inclusion after the inclusion of the slice
of the closed stratum of `s` of the boundary stratification in the slice of the boundary atlas. -/
theorem regStratumIicSliceInclusion_boundaryRegStratumSliceHomeomorph
    (y : σ.boundaryStratification.regStratumIic J s ↓∩
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    σ.regStratumIicSliceInclusion h s (σ.boundaryRegStratumSliceHomeomorph h s y) =
      𝒜.regLocusSliceBoundaryAtlasInclusion h
        (σ.boundaryStratification.regStratumIicSliceInclusion h s y) := by
  refine Subtype.ext ?_
  rw [ContinuousMap.coe_preimageValInclusion_apply, coe_boundaryRegStratumSliceHomeomorph_apply,
    coe_boundaryRegStratumIicHomeomorph_apply, coe_regLocusSliceBoundaryAtlasInclusion_apply,
    ContinuousMap.coe_preimageValInclusion_apply]

open _root_.CategoryTheory

/-- `boundaryRegStratumSliceHomeomorph` is compatible with `boundaryRegStratumIicHomeomorph`, as a
commutative square in `TopCat`: the inclusion of the slice of the closed stratum of `s` of the
boundary stratification in that closed stratum, followed by `boundaryRegStratumIicHomeomorph J s`,
is `boundaryRegStratumSliceHomeomorph h s` followed by the inclusion of `Y_J^s ↓∩ C_IJ` in
`Y_J^s`. -/
theorem ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph :
    TopCat.ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph J s)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumSliceHomeomorph h s)).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) := by
  ext y : 1
  exact (σ.coe_boundaryRegStratumSliceHomeomorph_apply h s y).symm

/-- `boundaryRegStratumSliceHomeomorph` is compatible with the inclusion of the slices, as a
commutative square in `TopCat`: the inclusion of the slice of the closed stratum of `s` of the
boundary stratification in the slice of the boundary atlas, followed by
`regLocusSliceBoundaryAtlasInclusion h`, is `boundaryRegStratumSliceHomeomorph h s` followed by
the inclusion of `Y_J^s ↓∩ C_IJ` in `C_IJ`. -/
theorem ofHom_regStratumIicSliceInclusion_comp_regLocusSliceBoundaryAtlasInclusion :
    TopCat.ofHom (σ.boundaryStratification.regStratumIicSliceInclusion h s) ≫
        TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumSliceHomeomorph h s)).hom ≫
        TopCat.ofHom (σ.regStratumIicSliceInclusion h s) := by
  ext y : 1
  exact (σ.regStratumIicSliceInclusion_boundaryRegStratumSliceHomeomorph h s y).symm

/-- `boundaryRegStratumSliceHomeomorph` is compatible with the footprint maps: the footprint map
`Y_J^s ↓∩ C_IJ → Y_I^s` of `σ` after it is `boundaryRegStratumIicHomeomorph I s` after the
footprint map of the slice of the closed stratum of `s` of the boundary stratification. -/
theorem regLocusSliceInterFootprint_boundaryRegStratumSliceHomeomorph
    (y : σ.boundaryStratification.regStratumIic J s ↓∩
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h) :
    𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)
        (σ.boundaryRegStratumSliceHomeomorph h s y) =
      σ.boundaryRegStratumIicHomeomorph I s
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s) y) := by
  refine Subtype.ext ?_
  rw [coe_regLocusSliceInterFootprint_apply, coe_boundaryRegStratumIicHomeomorph_apply,
    coe_regLocusSliceInterFootprint_apply, ← ContinuousMap.comp_apply
      (𝒜.regLocusBoundaryAtlasInclusion I),
    ← regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion, ContinuousMap.comp_apply]
  exact congrArg (𝒜.regLocusSliceFootprint h)
    (σ.regStratumIicSliceInclusion_boundaryRegStratumSliceHomeomorph h s y)

/-- `boundaryRegStratumSliceHomeomorph` is compatible with the footprint maps, as a commutative
square in `TopCat`: the footprint map of the slice of the closed stratum of `s` of the boundary
stratification, followed by `boundaryRegStratumIicHomeomorph I s`, is
`boundaryRegStratumSliceHomeomorph h s` followed by the footprint map `Y_J^s ↓∩ C_IJ → Y_I^s`
of `σ`. -/
theorem ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph :
    TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
        (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumSliceHomeomorph h s)).hom ≫
        TopCat.ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext y : 1
  exact (σ.regLocusSliceInterFootprint_boundaryRegStratumSliceHomeomorph h s y).symm

/-- **The normal coordinate of the slice of `σ`, read in the boundary stratification.** The
normal coordinate `s_(J∖I)` of the slice `C_IJ ∩ Y_J^s` of `σ`
(`isNormalCoordinate_regStratumSlice`), composed with `boundaryRegStratumIicHomeomorph J s`, is a
normal coordinate of the preimage of that slice, for the charts of the closed stratum of `s` of
the boundary stratification. -/
theorem isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice :
    letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    IsNormalCoordinate
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      ((fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
        ∘ σ.boundaryRegStratumIicHomeomorph J s)
      (σ.boundaryRegStratumIicHomeomorph J s ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
  letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  (σ.isNormalCoordinate_regStratumSlice h s).comp_of_finrank_eq
    (σ.boundaryRegStratumIicHomeomorph J s).isLocalHomeomorph rfl

/-- The normal coordinate `s_(J∖I)` of the boundary atlas on the closed stratum of `s` of the
boundary stratification is the normal coordinate `s_(J∖I)` of `𝒜` on `Y_J^s` after
`boundaryRegStratumIicHomeomorph J s`. -/
theorem kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp :
    (fun y : σ.boundaryStratification.regStratumIic J s ↦
        kuranishiSdiff 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J
          ((y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J) : 𝒜.boundary J)) =
      (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
        ∘ σ.boundaryRegStratumIicHomeomorph J s := by
  funext y α
  simp

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
