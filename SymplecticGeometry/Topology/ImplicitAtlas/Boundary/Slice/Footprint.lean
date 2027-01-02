/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Sign
import SymplecticGeometry.Topology.Category.TopCat.IsIso

/-!
# The footprint side of the slice square of the regular loci

Let `𝒜` be an implicit atlas with boundary (Pardon, Definition 3.2.1), `𝒜'` its boundary atlas
(Pardon, Definition 3.2.3), `I ⊆ J`, and suppose that
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, that is `dim X_I^reg ≠ 0`. Write
`C = regLocusSlice h ⊆ X_J^reg` for the slice over
`X_I^reg`, `ψ : C → X_I^reg` for its footprint map, `C'` for the slice of `𝒜'`,
`ι : C' → C` for the inclusion `regLocusSliceBoundaryAtlasInclusion h` and `ψ'` for the
footprint map of `C'`.

Read for the half-space models of the functionals at `J` and `I`, the normal coordinate of `C`
(`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`) charts `C` on the half-space of
`f`, and its manifold boundary `∂C` on `ker f`. This file gives

* `regLocusSliceBoundaryHomeomorph`: the homeomorphism `∂C ≃ₜ C'`, through the boundary slice of
  `∂X_J^reg` (`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`) and
  `regLocusBoundaryHomeomorph J`; followed by `ι` it is the inclusion of `∂C` into `C`, and the
  boundary slice homeomorphism followed by it is `regLocusBoundaryHomeomorph J` restricted to the
  boundary slice;
* `boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion`: read in
  `EuclideanHalfSpace (regLocusDim I - 1 + 1)`, the boundary `∂C` is the range of `ι`;
* `regLocusSliceFootprintBoundary`: the restriction `∂ψ : ∂C → ∂X_I^reg` of `ψ`;
* `regLocusSliceBoundaryOrientationSheafMap`: the isomorphism of sheaves of `k`-modules on `C`
  from the pushforward of the orientation sheaf of `∂C` to `ι_* ψ'^* o_(X'_I^reg)`, made of the
  identification of the orientation sheaf of `∂C` with the pullback along `∂ψ` of that of
  `∂X_I^reg`, the base change isomorphism of the square of `∂ψ`, `ψ'` and the two homeomorphisms,
  and `regLocusBoundaryOrientationSheafIso`;
* `orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap`:
  the untwisted form of the next statement. With `C` charted as a slice of `𝒜`, the inverse of
  the identification `ψ^* o_(X_I^reg) ≅ o_C` along the local homeomorphism `ψ`, followed by
  `ψ^*` of the boundary map `δ_I` and the base change morphism of the square of `ψ`, `ψ'` and
  the inclusions of the boundary atlas, is the change of the charts of `C` to the half-space
  ones, followed by the boundary map of `C` and by `regLocusSliceBoundaryOrientationSheafMap`;
* `regLocusFootprintBoundarySliceOrientationSheafMap_eq`: the morphism
  `regLocusFootprintBoundarySliceOrientationSheafMap` of `Boundary/Slice/Sign.lean`, the side of
  the slice square through the boundary map `δ_I`, is the slice isomorphism of `C`, followed by
  the boundary map `orientationSheafBoundaryMap` of `C` and by
  `regLocusSliceBoundaryOrientationSheafMap`. There is no sign in this step;
* `regLocusSliceBoundaryOrientationSheafMap_eq`: `regLocusSliceBoundaryOrientationSheafMap` is
  also the identification of the pushforwards along `∂C → C` and `∂C → C' → C`, followed by the
  pushforward along `ι` of the transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`
  along `∂C ≃ₜ C'` and of the inverse of the identification of the orientation sheaf of `C'`,
  charted as a slice of `𝒜'`, with the pullback along `ψ'` of that of `X'_I^reg`. It follows from
  the square
  `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph`.

The proof of the untwisted square combines the naturality of the boundary map of orientation
sheaves under local homeomorphisms
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_orientationSheafBoundaryMap`) with the
pasting of base change morphisms side by side
(`TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app`). The twisted statement follows from it
and the change of the models of `C` under the slice isomorphism
(`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom_orientationSheaf_congr`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TopologicalSpace Opposite Manifold
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The normal coordinate of the slice, for the half-space models.** Where
`halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, so is the functional at `J ⊇ I`, and
`s_(J∖I)` is a normal coordinate of the slice `regLocusSlice h` for the half-space models of these
functionals (`isNormalCoordinate_regLocusSlice`, through
`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`). -/
theorem isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    IsNormalCoordinate
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf))
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
      (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) (𝒜.regLocusSlice h) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero,
    halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  exact 𝒜.isNormalCoordinate_regLocusSlice h

/-- **The boundary of the slice is the slice of the boundary atlas.** Where
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the manifold boundary of the slice
`C = regLocusSlice h`, charted by `isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`, is
homeomorphic to the slice of the boundary atlas: the inverse of the homeomorphism
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` from the boundary slice of
`∂X_J^reg`, followed by `regLocusBoundaryHomeomorph J` restricted to that boundary slice
(`Homeomorph.sets`, with `regLocusBoundaryHomeomorph_preimage_regLocusSlice`). -/
def regLocusSliceBoundaryHomeomorph {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h) ≃ₜ
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
      hf).boundarySliceHomeomorph.symm.trans
    ((𝒜.regLocusBoundaryHomeomorph J
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
        (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm)

/-- The inclusion of the slices sends the image of a point `x` of `∂C` under
`regLocusSliceBoundaryHomeomorph` to `x`. -/
@[simp]
theorem regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h)) :
    𝒜.regLocusSliceBoundaryAtlasInclusion h (𝒜.regLocusSliceBoundaryHomeomorph h hf x) = x := by
  apply Subtype.ext
  simp [regLocusSliceBoundaryHomeomorph,
    regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]

/-- **The boundary of the slice is the range of the slice of the boundary atlas.** For `I ⊆ J`
with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the boundary of the slice
`C = regLocusSlice h`, charted by `isNormalCoordinate_regLocusSlice` and read in
`EuclideanHalfSpace (regLocusDim I - 1 + 1)` (`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`),
is the range of the inclusion `regLocusSliceBoundaryAtlasInclusion h` of the slice of the boundary
atlas. It follows from `regLocusSliceBoundaryHomeomorph`, once the charts of `C` from
`isNormalCoordinate_regLocusSlice` are matched with those from
`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`. -/
theorem boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    (𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice h) =
      Set.range (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
  let := 𝒜.regLocusChartedSpace J
  rw [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace]
  -- The charts of `Y_IJ` come from a normal coordinate for the models
  -- `modelWithCornersHalfSpaceOrSelf`, those of `regLocusSliceBoundaryHomeomorph` from one for the
  -- half-space models, which are equal to them but not by definition; so both models are
  -- generalized and then identified.
  have key : ∀ {I₁ : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))
      (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))}
      {J₁ : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))
      (HalfSpaceOrSelf.{w} (𝒜.regLocusDim J))}
      (p : IsNormalCoordinate J₁ I₁ (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y)
        (𝒜.regLocusSlice h)),
      (halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf = I₁ →
      (halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf) = J₁ →
      (letI := p.chartedSpace;
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h)) = Set.range (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
    rintro I₁ J₁ p rfl rfl
    let := p.chartedSpace
    refine Set.Subset.antisymm (fun x hx ↦ ⟨𝒜.regLocusSliceBoundaryHomeomorph h hf ⟨x, hx⟩, ?_⟩) ?_
    · exact
        (𝒜.regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply h hf ⟨x, hx⟩)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (𝒜.regLocusSliceBoundaryHomeomorph h hf).surjective y
      rw [𝒜.regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply h hf x]
      exact x.property
  exact key (𝒜.isNormalCoordinate_regLocusSlice h)
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf)
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero _)

/-- In `TopCat`: `regLocusSliceBoundaryHomeomorph`, as the isomorphism `TopCat.isoOfHomeo`,
followed by the inclusion of the slices is the inclusion of the manifold boundary of the slice into
the slice. -/
theorem isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (𝒜.regLocusSliceBoundaryHomeomorph h hf)).hom ≫
        TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h))) := by
  ext x
  simp

/-- In `TopCat`: the homeomorphism `SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`
from the boundary slice of `∂X_J^reg` to `∂C`, followed by `regLocusSliceBoundaryHomeomorph`, is
`regLocusBoundaryHomeomorph J` restricted to the boundary slice (`Homeomorph.sets`); all three
as the isomorphisms `TopCat.isoOfHomeo`. -/
theorem isoOfHomeo_hom_boundarySliceHomeomorph_comp_regLocusSliceBoundaryHomeomorph
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
          hf).boundarySliceHomeomorph).hom ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusSliceBoundaryHomeomorph h hf)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        ((𝒜.regLocusBoundaryHomeomorph J
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
          (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm)).hom := by
  ext x : 1
  simp [regLocusSliceBoundaryHomeomorph]

/-- In `TopCat`: `regLocusBoundaryHomeomorph J` restricted to the boundary slice of `∂X_J^reg`
(`Homeomorph.sets`), followed by the inclusion of the slices, is the homeomorphism
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` onto `∂C`, followed by the
inclusion of `∂C` into `C`; both homeomorphisms as the isomorphisms `TopCat.isoOfHomeo`. -/
theorem isoOfHomeo_hom_regLocusBoundaryHomeomorph_sets_comp_regLocusSliceBoundaryAtlasInclusion
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        ((𝒜.regLocusBoundaryHomeomorph J
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
          (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm)).hom ≫
        TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
            hf).boundarySliceHomeomorph).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocusSlice h))) := by
  rw [← isoOfHomeo_hom_boundarySliceHomeomorph_comp_regLocusSliceBoundaryHomeomorph, Category.assoc,
    isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion]

/-- **The footprint map on the boundaries.** Where `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`,
the restriction `∂ψ` of the footprint map `ψ = regLocusSliceFootprint h`, a local homeomorphism,
to the manifold boundaries of the slice and of `X_I^reg`, both read for the half-space model of
that functional (`IsLocalHomeomorph.restrictModelWithCornersBoundary`). It is reducible, so that
the lemmas about that restriction apply to it. -/
abbrev regLocusSliceFootprintBoundary {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    C(((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h),
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  (𝒜.isLocalHomeomorph_regLocusSliceFootprint h).restrictModelWithCornersBoundary
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl

/-- The square of the boundaries, in `TopCat`: `∂ψ` followed by `regLocusBoundaryHomeomorph I` is
`regLocusSliceBoundaryHomeomorph` followed by the footprint map of the slice of the boundary atlas.
-/
@[elementwise nosimp]
theorem ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    TopCat.ofHom (𝒜.regLocusSliceFootprintBoundary h hf) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusBoundaryHomeomorph I hf)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusSliceBoundaryHomeomorph h hf)).hom ≫
        TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h) := by
  refine TopCat.ext fun x ↦ ?_
  apply (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).injective
  have e := congrArg (· (𝒜.regLocusSliceBoundaryHomeomorph h hf x))
    (𝒜.regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion h)
  simp only [ContinuousMap.comp_apply,
    regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply] at e
  simp [← e, regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]

variable (k : Type w) [CommRing k]

/-- **The orientation sheaf of the boundary of the slice, carried to the boundary atlas.** Where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, let `C` be the slice
`regLocusSlice h`, charted by `isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`,
`j : ∂C → C` the inclusion of its manifold boundary, charted on `ker f`, `θ : ∂C ≃ₜ C'` the
homeomorphism `regLocusSliceBoundaryHomeomorph`, `ι : C' → C` the inclusion of the slices, and
`ψ'` the footprint map of `C'`. This is the morphism of sheaves of `k`-modules on `C`
from `j_* o_(∂C)` to `ι_* ψ'^* o_(X'_I^reg)`, made of `j_*` of the inverse of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `∂ψ = regLocusSliceFootprintBoundary h hf`,
the identification `j_* ≅ ι_* θ_*`, `ι_*` of the inverse of the base change isomorphism
`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the square
`ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph`, and `ι_* ψ'^*` of
`regLocusBoundaryOrientationSheafIso` (`regLocusSliceBoundaryOrientationSheafMap_def`). Each
step is an isomorphism. -/
def regLocusSliceBoundaryOrientationSheafMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h))))).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocusSlice h))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h))))).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        (𝒜.regLocusSliceFootprintBoundary h hf)
        ((𝒜.isLocalHomeomorph_regLocusSliceFootprint
          h).isLocalHomeomorph_restrictModelWithCornersBoundary _ _ rfl)).inv ≫
    (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
        h hf)).inv.app _ ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k) _ _
        (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)).inv.app _) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).map
        (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom)

/-- `regLocusSliceBoundaryOrientationSheafMap` is the pushforward of the inverse of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `∂ψ`, followed by the identification of the
pushforwards, the inverse base change isomorphism and `regLocusBoundaryOrientationSheafIso`. -/
theorem regLocusSliceBoundaryOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocusSlice h))))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
            (𝒜.regLocusSliceFootprintBoundary h hf)
            ((𝒜.isLocalHomeomorph_regLocusSliceFootprint
              h).isLocalHomeomorph_restrictModelWithCornersBoundary _ _ rfl)).inv ≫
        (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
            h hf)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k) _ _
            (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)).inv.app
            _) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).map
            (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom) :=
  (rfl)

open SymplecticGeometry.IsNormalCoordinate in
/-- **The untwisted boundary square on the slice, where `dim X_I^reg ≠ 0`.** Let
`f = halfSpaceFunctionalOrZero (regLocusDim I)` be nonzero, and chart `C` as a slice of `𝒜`
(`isNormalCoordinate_regLocusSlice`). The inverse of the isomorphism
`ψ^* o_(X_I^reg) ≅ o_C` of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map
`ψ`, followed by `ψ^*` of the boundary map `δ_I` (`regLocusOrientationSheafBoundaryMap`) and by
the base change morphism of the square
`ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion`, is the change of the charts
of `C` to those of its normal coordinate read for the half-space models
(`orientationSheaf_congr`), followed by the boundary map `orientationSheafBoundaryMap` of `C` and
by `regLocusSliceBoundaryOrientationSheafMap`. There is no sign. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace;
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocusSliceFootprint h)
          (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (𝒜.regLocusSliceFootprint h))).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)).app
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) =
      eqToHom (orientationSheaf_congr k
          (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
          (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
          (𝒜.isNormalCoordinate_regLocusSlice h)
          (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)) ≫
        (letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace;
          orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
          𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let hN := 𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf
  have hA := orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_pullback_map_eqToHom_congr k
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
    (𝒜.isNormalCoordinate_regLocusSlice h) hN _ (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)
  rw [𝒜.regLocusOrientationSheafBoundaryMap_of_ne_zero k I hf]
  simp only [Functor.map_comp, Category.assoc]
  -- First stage (`hA`): the change of the models of `C` and of `X_I^reg`, moved past the inverse
  -- pullback isomorphism of orientation sheaves along `ψ`.
  rw [reassoc_of% hA]
  refine whisker_eq _ ?_
  let := hN.chartedSpace
  -- Second stage (`hL`): the naturality of the boundary map under the local homeomorphism `ψ`,
  -- solved for the boundary map of `C` by moving both pullback isomorphisms across.
  have hL := orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_orientationSheafBoundaryMap k
    hf (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
    (M := 𝒜.regLocusSlice h) (M' := 𝒜.regLocus I) _ (𝒜.isLocalHomeomorph_regLocusSliceFootprint h)
  rw [← Iso.eq_inv_comp, ← Functor.mapIso_hom, ← Category.assoc, ← Category.assoc,
    ← Iso.comp_inv_eq, Functor.mapIso_inv] at hL
  rw [regLocusSliceBoundaryOrientationSheafMap_def, reassoc_of% hL]
  refine whisker_eq _ (whisker_eq _ ?_)
  -- Third stage (`hc`, `hn`): the base change morphism of the square of `∂ψ`, `ψ` and the
  -- boundary inclusions of `C` and `X_I^reg` is that of the square of `∂ψ`, `ψ'` and the two
  -- homeomorphisms pasted side by side with that of the square of `ψ'`, `ψ` and the
  -- inclusions of the boundary atlas (`hc`); the latter commutes with
  -- `regLocusBoundaryOrientationSheafIso` by naturality (`hn`), and the former cancels with the
  -- inverse base change isomorphism.
  have hc := TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app (ModuleCat.{w} k)
    (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)
    (𝒜.isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion h hf)
    (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)
    ((𝒜.isLocalHomeomorph_regLocusSliceFootprint
      h).ofHom_restrictModelWithCornersBoundary_comp_subtypeVal _ _ rfl)
    (orientationSheaf k
      (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ)))
  rw [TopCat.Sheaf.pullbackPushforwardBaseChange_naturality (ModuleCat.{w} k)
    (𝒜.ofHom_regLocusSliceFootprint_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom]
  rw [← reassoc_of% hc]
  refine whisker_eq _ (whisker_eq _ ?_)
  rw [← Functor.map_comp_assoc]
  open TopCat.Sheaf in
  rw [pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    (ModuleCat.{w} k) _ _
    (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)]
  -- what is left is the pushforward of an identity, composed with the same morphism
  simp

open SymplecticGeometry.IsNormalCoordinate in
/-- **The footprint side of the slice square, where `dim X_I^reg ≠ 0`.** Where
`halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the morphism
`regLocusFootprintBoundarySliceOrientationSheafMap`, made of the slice comparison of `𝒜` and the
boundary map `δ_I`, is the slice isomorphism `sliceOrientationSheafIso` of the normal coordinate
of `C` read for the half-space models (after the `eqToHom` that changes the model of
`X_J^reg`), followed by the boundary map `orientationSheafBoundaryMap` of `C` and by
`regLocusSliceBoundaryOrientationSheafMap`. There is no sign. -/
theorem regLocusFootprintBoundarySliceOrientationSheafMap_eq {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusFootprintBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      eqToHom (by rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]) ≫
        ((𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
          hf).sliceOrientationSheafIso k).hom ≫
        orientationSheafBoundaryMap k (𝒜.regLocusSlice h) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
        𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [regLocusFootprintBoundarySliceOrientationSheafMap_def, regLocusSliceNormalOrientationIso_hom]
  simp only [Category.assoc]
  -- the untwisted square, then the change of the models moved back past the slice isomorphism
  rw [𝒜.orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_regLocusOrientationSheafBoundaryMap
      k h hf,
    reassoc_of% sliceOrientationSheafIso_hom_comp_eqToHom_orientationSheaf_congr k
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm
      (𝒜.isNormalCoordinate_regLocusSlice h)
      (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf)]

/-- **`regLocusSliceBoundaryOrientationSheafMap` through the boundary atlas.** Where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, with `C`, `j : ∂C → C`,
`θ : ∂C ≃ₜ C'`, `ι : C' → C` and `ψ'` as in `regLocusSliceBoundaryOrientationSheafMap`, and `C'`
charted as a slice of the boundary atlas (`isNormalCoordinate_regLocusSlice`), the morphism
`regLocusSliceBoundaryOrientationSheafMap` is the identification `j_* ≅ ι_* θ_*`, followed by
`ι_*` of the transport `θ_* o_(∂C) ≅ o_(C')` of
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `θ` (the models `ker f` and that of
`X'_I^reg` have the same dimension, `finrank_ker_halfSpaceFunctionalOrZero_regLocusDim`), and by
`ι_*` of the inverse of the isomorphism `ψ'^* o_(X'_I^reg) ≅ o_(C')` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem regLocusSliceBoundaryOrientationSheafMap_eq {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
      letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
        h).chartedSpace
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.isoOfHomeo_hom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
            h hf)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
          ((orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k
              𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
                ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
              (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
              (𝒜.regLocusSliceBoundaryHomeomorph h hf)).hom ≫
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint
                h)).inv) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  -- the square of `∂ψ`, `ψ'`, `θ` and `regLocusBoundaryHomeomorph I`
  have hsq :=
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph
      k 𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
      (modelWithCornersHalfSpaceOrSelf
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
      (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
      (𝒜.regLocusSliceBoundaryHomeomorph h hf) (𝒜.regLocusBoundaryHomeomorph I hf)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h)
      (𝒜.regLocusSliceFootprintBoundary h hf)
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint h)
      ((𝒜.isLocalHomeomorph_regLocusSliceFootprint
        h).isLocalHomeomorph_restrictModelWithCornersBoundary _ _ rfl)
      (fun x ↦
        (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph_apply h hf x).symm)
  -- solve the square for `ψ'^*` of `regLocusBoundaryOrientationSheafIso`
  have hD := (Iso.eq_comp_inv _).2 hsq.symm
  rw [regLocusSliceBoundaryOrientationSheafMap_def, regLocusBoundaryOrientationSheafIso_def, hD]
  -- the base change morphism cancels with the inverse base change isomorphism
  rw [← TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom (ModuleCat.{w} k) _ _
    (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  -- the naturality of the identification `j_* ≅ ι_* θ_*`
  rw [TopCat.Sheaf.pushforwardCompIsoOfEq_inv_naturality_assoc]
  congr 1
  rw [← Functor.map_comp]
  congr 1
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end TauCeti.ImplicitAtlasWithBoundary

end
