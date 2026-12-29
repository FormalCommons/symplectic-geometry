/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceHalfSpace
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumBoundarySlice

/-!
# The boundary slice of a closed stratum in half-space models, as a slice of its boundary

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
write `m_I = ∑ α ∈ I, finrank ℝ (E α)`, `Y_J^t = σ.regStratumIic J t`,
`∂Y_J^t = σ.regStratumIio J t` and `C_IJ = 𝒜.regLocusSlice h`. Where the functional
`f_J = halfSpaceFunctionalOrZero (dim t + m_J).toNat` is nonzero, the charts of `Y_J^t` read on the
half-space of `f_J` give it a manifold boundary, and
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph` sends it onto `∂Y_J^t`. The normal coordinate
`s_(J ∖ I)` of `Y_J^t ↓∩ C_IJ` in these models
(`isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`) restricts to a normal coordinate
of the boundary slice `{x : ∂(Y_J^t) | ↑x ∈ Y_J^t ↓∩ C_IJ}`
(`SymplecticGeometry.IsNormalCoordinate.boundary`), while `CellLike/StratumBoundarySlice.lean`
charts `∂Y_J^t ↓∩ C_IJ` directly, as a slice of the manifold `∂Y_J^t` without boundary. This file
compares the two.

* The homeomorphism from the boundary slice onto `∂Y_J^t ↓∩ C_IJ` is
  `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph` of
  `isManifoldBoundaryPair_regStratumIic J t` for the set `C_IJ`; it keeps the underlying point of
  `X_J^reg` (`TauCeti.IsManifoldBoundaryPair.coe_boundaryPreimageHomeomorph_apply` and
  `TauCeti.IsManifoldBoundaryPair.coe_boundaryHomeomorph_apply`).
* `kuranishiSdiff_regStratumIio_comp_boundaryHomeomorph`: the normal coordinate `s_(J ∖ I)` of
  `∂Y_J^t ↓∩ C_IJ`, composed with `boundaryHomeomorph`, is the one of the boundary slice.
* `coe_regLocusSliceInterFootprint_boundaryPreimageHomeomorph_regStratumIic`: along that
  homeomorphism, the footprint map of `∂Y_J^t ↓∩ C_IJ` into `∂Y_I^t` is the footprint map of
  `Y_J^t ↓∩ C_IJ` into `Y_I^t` at the underlying point.
* `regStratumSliceFootprintBoundary`: where `f_I` is nonzero, that footprint map sends the
  boundary slice into the manifold boundary of `Y_I^t` for the half-space model of `f_I`; it is a
  local homeomorphism (`isLocalHomeomorph_regStratumSliceFootprintBoundary`), and followed by
  `boundaryHomeomorph` of `Y_I^t` it is the footprint map of `∂Y_J^t ↓∩ C_IJ` after the
  homeomorphism above (`boundaryHomeomorph_regStratumSliceFootprintBoundary_apply`, and in
  `TopCat` `ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph`).

These follow the comparison of `ImplicitAtlas/Boundary/SliceFootprint.lean` for the slices of the
regular loci (`regLocusSliceBoundaryHomeomorph`,
`ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph`) and
`kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph` of
`ImplicitAtlas/Boundary/SliceOrientationSheaf.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Set Topology SymplecticGeometry Set.Notation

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

/-- **The normal coordinates of the two boundary slices agree.** Where the functional
`halfSpaceFunctionalOrZero (dim t + m_J).toNat` is nonzero, `s_(J ∖ I)` on the manifold boundary
of `Y_J^t` for its half-space model, the function of the normal coordinate
`SymplecticGeometry.IsNormalCoordinate.boundary`, is `s_(J ∖ I)` on `∂Y_J^t`, the normal
coordinate of `isNormalCoordinate_regStratumIioSlice`, composed with
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph`. -/
theorem kuranishiSdiff_regStratumIio_comp_boundaryHomeomorph (I J : Finset A) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    (fun x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t) ↦
        kuranishiSdiff 𝒜.kuranishi I J (((x : σ.regStratumIic J t) : 𝒜.regLocus J) : T J)) =
      (fun y : σ.regStratumIio J t ↦
        kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J)) ∘
        (σ.isManifoldBoundaryPair_regStratumIic J t).boundaryHomeomorph hf := by
  funext x
  simp

/-- **The footprint maps of the two boundary slices agree.** For a point `x` of the boundary slice
`{x : ∂(Y_J^t) | ↑x ∈ Y_J^t ↓∩ C_IJ}`, the footprint map `∂Y_J^t ↓∩ C_IJ → ∂Y_I^t` at its image
under `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph` is, as a point of `X_I^reg`, the
footprint map `Y_J^t ↓∩ C_IJ → Y_I^t` at `x`. -/
theorem coe_regLocusSliceInterFootprint_boundaryPreimageHomeomorph_regStratumIic
    {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0)
    (x : letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      {x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t) |
          (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h}) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)
        ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph hf
          (𝒜.regLocusSlice h) x) : 𝒜.regLocus I) =
      𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)
        ⟨x, x.property⟩ := by
  have hx : ((((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph hf
      (𝒜.regLocusSlice h) x : σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) : σ.regStratumIio J t) :
        𝒜.regLocus J) = ((x.val : σ.regStratumIic J t) : 𝒜.regLocus J) := by
    simp
  simp only [coe_regLocusSliceInterFootprint_apply]
  congr 1
  -- Mathlib has no lemma for the underlying point of `ContinuousMap.restrictPreimage`, which is
  -- that of its argument by definition.
  exact Subtype.ext hx

/-- **The footprint map on the boundary slice.** For `I ⊆ J`, where the functional
`f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` is nonzero, the footprint map of
`∂Y_J^t ↓∩ C_IJ` into `∂Y_I^t`, read on the boundary slice `{x : ∂(Y_J^t) | ↑x ∈ Y_J^t ↓∩ C_IJ}`
through `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph` and on the manifold boundary
of `Y_I^t` for the half-space model of `f_I` through the inverse of
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph`. At each point it is the footprint map of
`Y_J^t ↓∩ C_IJ` (`coe_regStratumSliceFootprintBoundary_apply`). -/
def regStratumSliceFootprintBoundary {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    C({x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)).boundary
        (σ.regStratumIic J t) |
          (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h},
      ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t)) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf).symm.toContinuousMap.comp
    ((𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)).comp
      ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
        (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
        (𝒜.regLocusSlice h)).toContinuousMap)

/-- `regStratumSliceFootprintBoundary` followed by
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph` of `Y_I^t` is `boundaryPreimageHomeomorph` of
`Y_J^t` followed by the footprint map of `∂Y_J^t ↓∩ C_IJ`. -/
@[simp]
theorem boundaryHomeomorph_regStratumSliceFootprintBoundary_apply {I J : Finset A} (h : I ⊆ J)
    (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0)
    (x : letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      {x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)).boundary
        (σ.regStratumIic J t) |
          (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h}) :
    (σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf
        (σ.regStratumSliceFootprintBoundary h t hf x) =
      𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)
        ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h) x) := by
  simp [regStratumSliceFootprintBoundary]

/-- **The footprint map on the boundary slice is that of the slice.** At a point `x` of the
boundary slice `{x : ∂(Y_J^t) | ↑x ∈ Y_J^t ↓∩ C_IJ}`, `regStratumSliceFootprintBoundary` is, as a
point of `Y_I^t`, the footprint map `Y_J^t ↓∩ C_IJ → Y_I^t` at `x`; so the latter sends the
boundary slice into the manifold boundary of `Y_I^t`. -/
@[simp]
theorem coe_regStratumSliceFootprintBoundary_apply {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0)
    (x : letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      {x : ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)).boundary
        (σ.regStratumIic J t) |
          (x : σ.regStratumIic J t) ∈ σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h}) :
    (σ.regStratumSliceFootprintBoundary h t hf x : σ.regStratumIic I t) =
      𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)
        ⟨x, x.property⟩ := by
  apply Subtype.ext
  rw [← σ.coe_regLocusSliceInterFootprint_boundaryPreimageHomeomorph_regStratumIic h t,
    ← boundaryHomeomorph_regStratumSliceFootprintBoundary_apply,
    IsManifoldBoundaryPair.coe_boundaryHomeomorph_apply]

/-- The footprint map on the boundary slice is a local homeomorphism: it is the footprint map of
`∂Y_J^t ↓∩ C_IJ` (`isLocalHomeomorph_regLocusSliceInterFootprint`) between two homeomorphisms. -/
theorem isLocalHomeomorph_regStratumSliceFootprintBoundary {I J : Finset A} (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    IsLocalHomeomorph (σ.regStratumSliceFootprintBoundary h t hf) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph
      hf).symm.isLocalHomeomorph.comp
    ((𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)).comp
      ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph _
        (𝒜.regLocusSlice h)).isLocalHomeomorph)

/-- The square of the footprint maps on the boundaries, in `TopCat`:
`regStratumSliceFootprintBoundary` followed by `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph`
of `Y_I^t` is `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph` of `Y_J^t` followed by
the footprint map of `∂Y_J^t ↓∩ C_IJ`; both homeomorphisms as the isomorphisms
`TopCat.isoOfHomeo`. -/
theorem ofHom_regStratumSliceFootprintBoundary_comp_boundaryHomeomorph {I J : Finset A}
    (h : I ⊆ J) (t : S)
    (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    TopCat.ofHom (σ.regStratumSliceFootprintBoundary h t hf) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
            (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
            (𝒜.regLocusSlice h))).hom ≫
        TopCat.ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)) := by
  ext x
  simp

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
