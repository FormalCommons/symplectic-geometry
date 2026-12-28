/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.HalfSpaceBoundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.SliceFootprint
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The slice of the boundary atlas and the boundary slice of the regular locus

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `𝒜'` its boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`,
Pardon, Definition 3.2.3), and `I ⊆ J`. Where `halfSpaceFunctionalOrZero (regLocusDim J)` is
nonzero, `φ_J = regLocusBoundaryHomeomorph J` identifies the manifold boundary `∂X_J^reg`
with the regular locus `X'_J^reg` of `𝒜'`. This file compares, along `φ_J`, the normal
coordinates of the slice of `𝒜'` over `X'_I^reg` and of the boundary slice
`{x : ∂X_J^reg | ↑x ∈ regLocusSlice h}` of `𝒜`, and then their slice isomorphisms of
orientation sheaves (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`).

## Main results

* `kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph`: the normal coordinate
  `s_(J∖I)` of the slice of `𝒜'`, composed with `φ_J`, is the restriction to `∂X_J^reg` of
  the normal coordinate `s_(J∖I)` of the slice of `𝒜`. This is the hypothesis `hν` of
  `SymplecticGeometry.IsNormalCoordinate`'s lemma
  `pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq` for
  `φ_J`, with the identity as the linear equivalence `L`.
* `pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary`: where
  `halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, write `S` for the boundary slice of
  `∂X_J^reg`, `C'` for the slice of `𝒜'` and `φ_S : S ≃ₜ C'` for the restriction of
  `φ_J`, which `Homeomorph.sets` builds from `regLocusBoundaryHomeomorph_preimage_regLocusSlice`.
  The slice isomorphism of `S`, pushed forward along `φ_S` and followed by the transport of
  orientation sheaves along `φ_S`, is the inverse base change isomorphism of the square of `φ_S`
  and `φ_J`, followed by `regLocusBoundaryOrientationSheafIso J` and the slice isomorphism of
  `C'`, with the twist moved past the pushforward. This applies
  `SymplecticGeometry.IsNormalCoordinate`'s lemma
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
  to the normal coordinates `IsNormalCoordinate.boundary` of
  `isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners` and
  `isNormalCoordinate_regLocusSlice` of `𝒜'`, with the identity as `L` and the first result as
  the hypothesis `hν`, and removes the twist by the identity of the orientation line.
* `regLocusBoundarySliceOrientationSheafMap_eq`: where `halfSpaceFunctionalOrZero (regLocusDim I)`
  is nonzero, the side `regLocusBoundarySliceOrientationSheafMap` of the slice square of
  `Boundary/SliceSign.lean`, through `δ_J` and the slice comparison of the boundary atlas, is
  `IsNormalCoordinate.boundarySliceOrientationSheafMap` of the slice `C`, read for the half-space
  models, followed by `regLocusSliceBoundaryOrientationSheafMap`. There is no sign. The proof
  unfolds both sides, uses the second result to replace the slice isomorphism of `C'`, splits the
  transport along `φ_S` as the transport along `boundarySliceHomeomorph` followed by the one along
  `regLocusSliceBoundaryHomeomorph` (`orientationSheafPushforwardIsoOfFinrankEq_hom_of_comp_eq`),
  and pastes the base change morphisms of the squares of `φ_S`, `φ_J` and of the inclusions of
  the slices (`TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

open Set CategoryTheory MonoidalClosed Manifold TopologicalSpace
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

section NormalCoordinate

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The normal coordinates of the two slices agree along `regLocusBoundaryHomeomorph`.** Where
`halfSpaceFunctionalOrZero (regLocusDim J)` is nonzero, the extra obstruction `s_(J∖I)` of the
boundary atlas on its regular locus at `J`, composed with `regLocusBoundaryHomeomorph J`, is the
restriction of the extra obstruction `s_(J∖I)` of `𝒜` to the manifold boundary of `X_J^reg`. -/
theorem kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph (I J : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    (fun x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus J) ↦ kuranishiSdiff 𝒜.kuranishi I J (x : 𝒜.regLocus J)) =
      (fun y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J ↦
        kuranishiSdiff 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J y) ∘
        𝒜.regLocusBoundaryHomeomorph J hf := by
  funext x α
  simp

end NormalCoordinate

section SliceOrientationSheafIso

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **Naturality of the slice isomorphisms along `regLocusBoundaryHomeomorph`, in pushforward
form.** Let `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, so that the functional
at `J` is nonzero too. Write `φ_J = regLocusBoundaryHomeomorph J : ∂X_J^reg ≃ₜ X'_J^reg`, `S` for
the boundary slice `{x : ∂X_J^reg | ↑x ∈ regLocusSlice h}`, `C'` for the slice of the boundary
atlas, `φ_S : S ≃ₜ C'` for the restriction `Homeomorph.sets` of `φ_J`
(`regLocusBoundaryHomeomorph_preimage_regLocusSlice`), `i`, `i'` for the inclusions of `C'` and
`S`, and `Hom(Λ, -)` for the twist by `Λ = k ⊗ o_(E_(J∖I))`.

Then the pushforward along `φ_S` of the slice isomorphism of `S` (for the normal coordinate
`IsNormalCoordinate.boundary` of `isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`),
followed by the transport `orientationSheafPushforwardIsoOfFinrankEq` along `φ_S`, equals the
composite of the move of the twist past `(φ_S)_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`),
the twist of the inverse base change isomorphism `(φ_S)_* i'^* ≅ i^* (φ_J)_*` followed by `i^*` of
`regLocusBoundaryOrientationSheafIso J`, and the slice isomorphism of `C'` (for
`isNormalCoordinate_regLocusSlice` of the boundary atlas). -/
theorem pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
      hf).boundary.chartedSpace
    letI := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
      h).chartedSpace
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
        (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap)).map
        ((𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
          hf).boundary.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPushforwardIsoOfFinrankEq k _ _
        (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
        ((𝒜.regLocusBoundaryHomeomorph J
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
          (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap
        (Homeomorph.isHomeomorph _)).hom =
    (TopCat.Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
          (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
              (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
              (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}))).obj
          (orientationSheaf k
            (((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
              (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
              (𝒜.regLocus J))
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ))))).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal
            {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
              (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
              (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}))
          (i := TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph J
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).toContinuousMap)
          (i' := TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
            (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))
          (by ext x : 1; simp)
          (Homeomorph.isInducing _) (Homeomorph.isInducing _) (Homeomorph.surjective _)).inv.app
            (orientationSheaf k
              (((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
                (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
                (𝒜.regLocus J))
              𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
                ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ))) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            (𝒜.regLocusBoundaryOrientationSheafIso k J
              (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).hom) ≫
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
        h).sliceOrientationSheafIso k).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  have hfJ := 𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf
  -- the lemma's name is too long to be indented
  open IsNormalCoordinate in
  have key :=
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice h)
    (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).boundary
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim J)
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I) (𝒜.regLocusBoundaryHomeomorph J hfJ)
    ((𝒜.regLocusBoundaryHomeomorph J hfJ).sets
      (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h hfJ).symm)
    (Homeomorph.subtype_apply_coe _ _) (ContinuousLinearEquiv.refl ℝ _)
    (𝒜.kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph I J hfJ)
  -- the transports of the statement in their `Homeomorph` form, as in `key`
  rw [← orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq]
  refine key.trans ?_
  -- the twist by the base change of the identity of the orientation line is the identity,
  -- and `regLocusBoundaryOrientationSheafIso` is the transport along `φ_J`, in `key`'s form
  simp [regLocusBoundaryOrientationSheafIso_def,
    ← orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq]


open IsNormalCoordinate in
/-- **The boundary-atlas side of the slice square, where `dim X_I^reg ≠ 0`.** Where
`halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the morphism
`regLocusBoundarySliceOrientationSheafMap`, made of the boundary map `δ_J` and the slice comparison
of the boundary atlas, is the `eqToHom` that changes the model of `X_J^reg`, followed by
`IsNormalCoordinate.boundarySliceOrientationSheafMap` of the normal coordinate of the slice read
for the half-space models (`isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners`), and by
`regLocusSliceBoundaryOrientationSheafMap`. There is no sign. Together with
`regLocusFootprintBoundarySliceOrientationSheafMap_eq`, this reduces the slice square to the
boundary map of orientation sheaves on the slice. -/
theorem regLocusBoundarySliceOrientationSheafMap_eq {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusBoundarySliceOrientationSheafMap k h =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      eqToHom (by rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]) ≫
        (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
          hf).boundarySliceOrientationSheafMap k
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero
            (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)) ≫
        𝒜.regLocusSliceBoundaryOrientationSheafMap k h hf := by
  refine Eq.symm ?_
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  have hfJ := 𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf
  rw [regLocusBoundarySliceOrientationSheafMap_def,
    IsNormalCoordinate.boundarySliceOrientationSheafMap_def,
    regLocusSliceBoundaryOrientationSheafMap_eq,
    𝒜.regLocusOrientationSheafBoundaryMap_of_ne_zero k J hfJ, regLocusSliceNormalOrientationIso_hom]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map]
  refine whisker_eq _ (whisker_eq _ ?_)
  -- cancel the trailing inverse footprint identification of the boundary atlas
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  -- naturality of the base change morphism of the square of slice inclusions
  have hn := congrArg (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
    ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h)).naturality
      (𝒜.regLocusBoundaryOrientationSheafIso k J hfJ).hom)
  simp only [Functor.comp_map, Functor.map_comp] at hn
  rw [reassoc_of% hn, TopCat.Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc]
  -- the naturality of the slice isomorphisms along `regLocusBoundaryHomeomorph`, solved for the
  -- slice isomorphism of the boundary atlas
  have N := 𝒜.pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary k h hf
  rw [Iso.eq_inv_comp, Functor.map_comp, Category.assoc, ← Iso.app_inv, ← Functor.mapIso_inv,
    Iso.eq_inv_comp] at N
  have N2 := congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
    (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map N.symm
  simp only [Functor.map_comp, Functor.mapIso_hom, Iso.app_hom] at N2
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ N2))).symm
  -- the transport along `φ_S` is the transport along the boundary slice homeomorphism followed by
  -- the one along `θ = regLocusSliceBoundaryHomeomorph`
  let := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
    hf).boundary.chartedSpace
  let := (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice
    h).chartedSpace
  have hθ : TopCat.ofHom (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
        hf).boundarySliceHomeomorph.toContinuousMap ≫
      TopCat.ofHom (𝒜.regLocusSliceBoundaryHomeomorph h hf).toContinuousMap =
      TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
        (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h
            hf)).symm).toContinuousMap := by
    ext x : 1
    apply (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion h).injective
    apply Subtype.ext
    simp [IsNormalCoordinate.coe_coe_boundarySliceHomeomorph_apply,
      coe_regLocusSliceBoundaryAtlasInclusion_apply,
      regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]
  have hτ := orientationSheafPushforwardIsoOfFinrankEq_hom_of_comp_eq k
    𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
      ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
    𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
      ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
    (modelWithCornersHalfSpaceOrSelf (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
    rfl
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I)
    (𝒜.finrank_ker_halfSpaceFunctionalOrZero_regLocusDim I) _
    (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
      hf).boundarySliceHomeomorph.isHomeomorph _
    (𝒜.regLocusSliceBoundaryHomeomorph h hf).isHomeomorph _ (Homeomorph.isHomeomorph _) hθ
  have hτ' := congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map hτ
  simp only [Functor.map_comp] at hτ'
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (whisker_eq _ hτ')))))).symm
  -- the transport along the boundary slice homeomorphism, across models of one vector space
  -- the lemma's name is too long to be indented
  have hβ :=
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph
      k 𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ)) rfl
      (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).boundarySliceHomeomorph
  rw [← hβ, orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq,
    (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion h
        hf)).inv.naturality_assoc]
  simp only [← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  simp only [Category.assoc]
  -- move the slice isomorphism of the boundary slice to the end on both sides
  have hc := congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
    ((TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k) hθ).inv.naturality
      ((𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
        hf).boundary.sliceOrientationSheafIso k).hom)
  simp only [Functor.map_comp, Functor.comp_map] at hc
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    hc))))).symm
  rw [(TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k) _ _).hom.naturality_assoc, Functor.comp_map,
    (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion h
        hf)).inv.naturality]
  simp only [← Category.assoc]
  refine eq_whisker ?_ _
  simp only [Category.assoc]
  -- paste the base change morphisms of the squares of `φ_S`, `φ_J` and of the slice inclusions
  have hφι : TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
      (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap ≫
      TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
        hf).boundarySliceHomeomorph).hom ≫
      TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h))) := by
    rw [← hθ, Category.assoc,
      ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion]
    rfl
  have hcomp := TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app (ModuleCat.{w} k)
    (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion J
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf))
    hφι
    (by ext x : 1; simp)
    (𝒜.ofHom_subtypeVal_regLocusSlice_comp_regLocusBoundaryAtlasInclusion h)
    (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h
      hf).subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp
    (orientationSheaf k
      (((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
        (𝒜.regLocus J))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ)))
  have hcomp' := congrArg (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map hcomp
  simp only [Functor.map_comp] at hcomp'
  -- the base change isomorphism of the square of `φ_S` and `φ_J`, as in the goal
  have e := congrArg (fun t ↦ NatTrans.app t
      (orientationSheaf k
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
          (𝒜.regLocus J))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ))))
    (TopCat.Sheaf.pullbackPushforwardBaseChangeIso_hom (ModuleCat.{w} k)
      (f' := TopCat.ofHom (ContinuousMap.subtypeVal
        {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
          (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}))
      (i := TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).toContinuousMap)
      (i' := TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
        (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap)
      (f := TopCat.ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))
      (by ext x : 1; simp) (Homeomorph.isInducing _) (Homeomorph.isInducing _)
      (Homeomorph.surjective _))
  have hp := TopCat.Sheaf.pushforwardSheafComposeIso_hom_naturality
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
    (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))
    ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      (f' := TopCat.ofHom (ContinuousMap.subtypeVal
        {x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
          (𝒜.regLocus J) | (x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}))
      (i := TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).toContinuousMap)
      (i' := TopCat.ofHom ((𝒜.regLocusBoundaryHomeomorph J
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).sets
        (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).symm).toContinuousMap)
      (f := TopCat.ofHom (ContinuousMap.subtypeVal
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))
      (by ext x : 1; simp)).app
      (orientationSheaf k
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).boundary
          (𝒜.regLocus J))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))) →ₗ[ℝ] ℝ))))
  rw [← e] at hp hcomp'
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ ((reassoc_of% hp) _)))
  refine Eq.trans ?_ ((reassoc_of% hcomp') _).symm
  refine whisker_eq _ ?_
  -- what is left are identifications of pushforwards
  open TopCat.Sheaf in
  exact
    pushforwardSheafComposeIso_hom_comp_pushforwardComp_hom_app_comp_pushforwardCompIsoOfEq_inv_app
      _ (𝒜.ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion h hf)
      hθ hφι _
end SliceOrientationSheafIso

end TauCeti.ImplicitAtlasWithBoundary

end
